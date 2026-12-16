/* maxilism | CC BY 4.0 */
/*
 * cdag_sim.c — Fast C99 Dual Simulator & Exact Lockstep Verifier for
 * Contextual-DAG Binary Turing Machines and Abstract Register Machines.
 *
 * Build: gcc -O3 -Wall -Wextra -std=c99 -o cdag_sim sim/cdag_sim.c
 *
 * Modes:
 *   1) blank <tm_file> <start_state> <max_steps>
 *        Run binary TM from all-zero tape; print final state, head, ones, span.
 *   2) lockstep <tm_file> <prog_file> <root_state> <num_regs> <win_width>
 *               <init_pc> <init_regs_csv> <max_rm_steps>
 *               [clean <start_state> <boot_steps>]
 *        Run compiled TM and abstract RMProg in EXACT instruction-by-instruction
 *        lockstep, verifying PC, all R registers, homeGuard, and ZERO tape debris
 *        after EVERY single register-machine instruction!
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_STATES 4096
#define MAX_REGS   64
#define MAX_PATH   256
#define INIT_TAPE_CAP (1 << 20) /* 1 MiB initial tape, grows dynamically if needed */

static const uint8_t HOME_GUARD[8] = {0, 1, 1, 1, 1, 1, 1, 0};

typedef struct {
    int8_t defined;
    uint8_t write;
    int8_t dir;   /* -1 = L, +1 = R */
    int16_t next;
} Trans;

typedef struct {
    int n_states;
    Trans t[MAX_STATES][2];
} TM;

typedef enum {
    RM_INC = 0,
    RM_DEC = 1,
    RM_JMP = 2,
    RM_HALT = 3
} RMKind;

typedef struct {
    RMKind kind;
    int reg;
    int nxt;
    int zero;
    char path[MAX_PATH];
    int path_len;
} RMInstr;

typedef struct TrieNode {
    int child[2];
    int site_id; /* >= 0 if leaf, -1 otherwise */
} TrieNode;

typedef struct {
    int n_sites;
    RMInstr *ins;
    TrieNode *trie;
    int n_trie;
    int trie_cap;
} RMProg;

typedef struct {
    uint8_t *buf;
    int64_t cap;
    int64_t offset; /* tape coordinate x lives at buf[x + offset] */
    int64_t min_x;
    int64_t max_x;
    int64_t ones;
} Tape;

static void tape_init(Tape *tp) {
    tp->cap = INIT_TAPE_CAP;
    tp->buf = (uint8_t *)calloc((size_t)tp->cap, 1);
    if (!tp->buf) { fprintf(stderr, "OOM\n"); exit(1); }
    tp->offset = tp->cap / 2;
    tp->min_x = 0;
    tp->max_x = -1;
    tp->ones = 0;
}

static void tape_free(Tape *tp) {
    free(tp->buf);
    tp->buf = NULL;
}

static void tape_ensure(Tape *tp, int64_t x) {
    int64_t idx = x + tp->offset;
    if (idx >= 16 && idx < tp->cap - 16) return;
    int64_t new_cap = tp->cap * 2;
    int64_t new_offset = tp->offset + (new_cap - tp->cap) / 2;
    while (x + new_offset < 16 || x + new_offset >= new_cap - 16) {
        new_cap *= 2;
        new_offset = tp->offset + (new_cap - tp->cap) / 2;
    }
    uint8_t *nb = (uint8_t *)calloc((size_t)new_cap, 1);
    if (!nb) { fprintf(stderr, "OOM growing tape\n"); exit(1); }
    memcpy(nb + (new_offset - tp->offset), tp->buf, (size_t)tp->cap);
    free(tp->buf);
    tp->buf = nb;
    tp->cap = new_cap;
    tp->offset = new_offset;
}

static inline uint8_t tape_get(const Tape *tp, int64_t x) {
    int64_t idx = x + tp->offset;
    if (idx < 0 || idx >= tp->cap) return 0;
    return tp->buf[idx];
}

static inline void tape_set(Tape *tp, int64_t x, uint8_t v) {
    tape_ensure(tp, x);
    int64_t idx = x + tp->offset;
    uint8_t old = tp->buf[idx];
    if (old == v) return;
    tp->buf[idx] = v;
    if (v) {
        tp->ones++;
        if (tp->ones == 1) {
            tp->min_x = tp->max_x = x;
        } else {
            if (x < tp->min_x) tp->min_x = x;
            if (x > tp->max_x) tp->max_x = x;
        }
    } else {
        tp->ones--;
    }
}

static void tape_recompute_bounds(Tape *tp) {
    if (tp->ones == 0) {
        tp->min_x = 0;
        tp->max_x = -1;
        return;
    }
    while (tp->min_x <= tp->max_x && !tape_get(tp, tp->min_x)) tp->min_x++;
    while (tp->max_x >= tp->min_x && !tape_get(tp, tp->max_x)) tp->max_x--;
}

static int parse_trans_tok(const char *tok, Trans *out) {
    if (strcmp(tok, "---") == 0) {
        out->defined = 0;
        out->write = 0;
        out->dir = 0;
        out->next = -1;
        return 1;
    }
    if ((tok[0] != '0' && tok[0] != '1') || (tok[1] != 'L' && tok[1] != 'R')) return 0;
    out->defined = 1;
    out->write = (uint8_t)(tok[0] - '0');
    out->dir = (tok[1] == 'R') ? 1 : -1;
    out->next = (int16_t)atoi(tok + 2);
    return 1;
}

static int load_tm(const char *path, TM *tm) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen tm"); return 0; }
    tm->n_states = 0;
    char line[256];
    while (fgets(line, sizeof(line), f)) {
        char a[64], b[64];
        if (sscanf(line, " %63s %63s", a, b) != 2) continue;
        if (a[0] == '#') continue;
        if (tm->n_states >= MAX_STATES) { fclose(f); return 0; }
        if (!parse_trans_tok(a, &tm->t[tm->n_states][0]) ||
            !parse_trans_tok(b, &tm->t[tm->n_states][1])) {
            fprintf(stderr, "Bad TM line %d: %s", tm->n_states, line);
            fclose(f);
            return 0;
        }
        tm->n_states++;
    }
    fclose(f);
    return 1;
}

static int trie_new(RMProg *p) {
    if (p->n_trie >= p->trie_cap) {
        p->trie_cap = p->trie_cap ? p->trie_cap * 2 : 1024;
        p->trie = (TrieNode *)realloc(p->trie, (size_t)p->trie_cap * sizeof(TrieNode));
        if (!p->trie) { fprintf(stderr, "OOM trie\n"); exit(1); }
    }
    int id = p->n_trie++;
    p->trie[id].child[0] = -1;
    p->trie[id].child[1] = -1;
    p->trie[id].site_id = -1;
    return id;
}

static int load_rm_prog(const char *path, RMProg *p) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen prog"); return 0; }
    memset(p, 0, sizeof(*p));
    int cap = 1024;
    p->ins = (RMInstr *)malloc((size_t)cap * sizeof(RMInstr));
    trie_new(p); /* root = 0 */

    char line[512];
    while (fgets(line, sizeof(line), f)) {
        char pstr[MAX_PATH], kstr[32];
        int reg = -1, nxt = -1, zero = -1;
        int n = sscanf(line, " %255s %31s %d %d %d", pstr, kstr, &reg, &nxt, &zero);
        if (n < 2 || pstr[0] == '#') continue;
        if (p->n_sites >= cap) {
            cap *= 2;
            p->ins = (RMInstr *)realloc(p->ins, (size_t)cap * sizeof(RMInstr));
        }
        int id = p->n_sites++;
        RMInstr *in = &p->ins[id];
        if (strcmp(kstr, "INC") == 0) in->kind = RM_INC;
        else if (strcmp(kstr, "DEC") == 0) in->kind = RM_DEC;
        else if (strcmp(kstr, "JMP") == 0) in->kind = RM_JMP;
        else if (strcmp(kstr, "HALT") == 0) in->kind = RM_HALT;
        else { fprintf(stderr, "Unknown RM kind: %s\n", kstr); fclose(f); return 0; }
        in->reg = reg;
        in->nxt = nxt;
        in->zero = zero;
        strncpy(in->path, pstr, MAX_PATH - 1);
        in->path[MAX_PATH - 1] = '\0';
        in->path_len = (int)strlen(in->path);

        /* Insert path into binary trie */
        int cur = 0;
        for (int i = 0; i < in->path_len; i++) {
            int bit = (in->path[i] == '1') ? 1 : 0;
            if (p->trie[cur].child[bit] < 0) {
                int nc = trie_new(p);
                p->trie[cur].child[bit] = nc;
            }
            cur = p->trie[cur].child[bit];
        }
        p->trie[cur].site_id = id;
    }
    fclose(f);
    return 1;
}

static int locate_path_on_tape(const RMProg *p, const Tape *tp, int64_t head, int64_t gate_dist) {
    int cur = 0;
    int64_t j = 0;
    while (p->trie[cur].site_id < 0) {
        if (j >= gate_dist) return -1;
        /* tape bit 1 = logical 0; tape bit 0 = logical 1 */
        int lbit = tape_get(tp, head - j) ? 0 : 1;
        int nxt = p->trie[cur].child[lbit];
        if (nxt < 0) return -1;
        cur = nxt;
        j++;
    }
    /* Verify remaining cells in address window are all logical 0 (= tape 1 padding)! */
    for (; j < gate_dist; j++) {
        if (!tape_get(tp, head - j)) return -1;
    }
    return p->trie[cur].site_id;
}

static void build_canonical_frame(
    Tape *tp,
    const char *path,
    int path_len,
    const int64_t *regs,
    int num_regs,
    int win_width,
    int64_t head
) {
    for (int i = 0; i < 8; i++) {
        if (HOME_GUARD[i]) tape_set(tp, head + 1 + i, 1);
    }
    for (int j = 0; j < win_width; j++) {
        uint8_t bit = (j < path_len) ? (uint8_t)(1 - (path[j] - '0')) : 1;
        if (bit) tape_set(tp, head - j, 1);
    }
    int64_t pos = head - win_width - 2;
    for (int r = 0; r < num_regs; r++) {
        for (int64_t k = 0; k < regs[r] + 1; k++) {
            tape_set(tp, pos--, 1);
        }
        pos--; /* separator 0 */
    }
}

static int verify_frame(
    Tape *tp,
    int64_t head,
    int num_regs,
    const RMProg *prog,
    int expected_pc,
    const int64_t *expected_regs,
    int64_t *out_gate_dist,
    char *errbuf,
    size_t errsz
) {
    tape_recompute_bounds(tp);
    /* 1. Check homeGuard */
    for (int i = 0; i < 8; i++) {
        if (tape_get(tp, head + 1 + i) != HOME_GUARD[i]) {
            snprintf(errbuf, errsz, "homeGuard mismatch at +%d", i + 1);
            return 0;
        }
    }
    /* 2. Check no right tape debris */
    if (tp->ones == 0 || tp->max_x > head + 8) {
        snprintf(errbuf, errsz, "right tape debris max_x=%lld (head=%lld)",
                 (long long)tp->max_x, (long long)head);
        return 0;
    }
    /* 3. Parse R unary register blocks going right from min_x */
    int64_t pos = tp->min_x;
    int64_t rev_regs[MAX_REGS];
    for (int k = 0; k < num_regs; k++) {
        int64_t cnt = 0;
        while (tape_get(tp, pos)) { cnt++; pos++; }
        if (cnt < 1) {
            snprintf(errbuf, errsz, "missing register block %d at x=%lld",
                     num_regs - 1 - k, (long long)pos);
            return 0;
        }
        rev_regs[k] = cnt - 1;
        if (k < num_regs - 1) {
            if (tape_get(tp, pos) || !tape_get(tp, pos + 1)) {
                snprintf(errbuf, errsz, "bad separator after reg %d at x=%lld",
                         num_regs - 1 - k, (long long)pos);
                return 0;
            }
            pos++;
        }
    }
    /* 4. Check double-zero gate at pos, pos+1 */
    if (tape_get(tp, pos) || tape_get(tp, pos + 1)) {
        snprintf(errbuf, errsz, "missing double-zero gate at %lld,%lld",
                 (long long)pos, (long long)(pos + 1));
        return 0;
    }
    int64_t gate_right = pos + 1;
    int64_t gate_dist = head - gate_right;
    if (gate_dist < 1) {
        snprintf(errbuf, errsz, "invalid gate_dist=%lld", (long long)gate_dist);
        return 0;
    }
    *out_gate_dist = gate_dist;

    /* 5. Compare registers */
    for (int r = 0; r < num_regs; r++) {
        int64_t got = rev_regs[num_regs - 1 - r];
        if (got != expected_regs[r]) {
            snprintf(errbuf, errsz, "reg[%d] mismatch: tape=%lld vs rm=%lld",
                     r, (long long)got, (long long)expected_regs[r]);
            return 0;
        }
    }

    /* 6. Decode and compare PC */
    int got_pc = locate_path_on_tape(prog, tp, head, gate_dist);
    if (got_pc != expected_pc) {
        snprintf(errbuf, errsz, "pc mismatch: tape=%d vs rm=%d (gate_dist=%lld)",
                 got_pc, expected_pc, (long long)gate_dist);
        return 0;
    }
    return 1;
}

static int run_blank_mode(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s blank <tm_file> <start_state> <max_steps>\n", argv[0]);
        return 2;
    }
    TM tm;
    if (!load_tm(argv[2], &tm)) return 1;
    int q = atoi(argv[3]);
    int64_t max_steps = atoll(argv[4]);

    Tape tp;
    tape_init(&tp);
    int64_t h = 0;
    int64_t step = 0;
    int halted = 0;

    for (; step < max_steps; step++) {
        uint8_t b = tape_get(&tp, h);
        Trans tr = tm.t[q][b];
        if (!tr.defined) { halted = 1; step++; break; }
        tape_set(&tp, h, tr.write);
        h += tr.dir;
        q = tr.next;
    }
    tape_recompute_bounds(&tp);
    printf("OK blank steps=%lld halted=%d state=%d head=%lld ones=%lld span=[%lld..%lld]\n",
           (long long)step, halted, q, (long long)h, (long long)tp.ones,
           (long long)tp.min_x, (long long)tp.max_x);
    tape_free(&tp);
    return 0;
}

static int run_lockstep_mode(int argc, char **argv) {
    if (argc < 10) {
        fprintf(stderr,
                "Usage: %s lockstep <tm_file> <prog_file> <root_state> <num_regs> "
                "<win_width> <init_pc> <init_regs_csv> <max_rm_steps> "
                "[clean <start_state> <boot_steps>]\n",
                argv[0]);
        return 2;
    }
    TM tm;
    RMProg prog;
    if (!load_tm(argv[2], &tm)) return 1;
    if (!load_rm_prog(argv[3], &prog)) return 1;
    int root_state = atoi(argv[4]);
    int num_regs = atoi(argv[5]);
    int win_width = atoi(argv[6]);
    int pc = atoi(argv[7]);
    int64_t max_rm_steps = atoll(argv[9]);

    int64_t regs[MAX_REGS];
    memset(regs, 0, sizeof(regs));
    {
        const char *p = argv[8];
        int idx = 0;
        while (*p && idx < num_regs) {
            char *endp = NULL;
            regs[idx++] = strtoll(p, &endp, 10);
            if (!endp || endp == p) break;
            p = (*endp == ',') ? (endp + 1) : endp;
        }
    }

    Tape tp;
    tape_init(&tp);
    int q = root_state;
    int64_t h = 0;
    int64_t frame_head = 0;
    int64_t tm_steps = 0;

    if (argc >= 13 && strcmp(argv[10], "clean") == 0) {
        q = atoi(argv[11]);
        int64_t boot_steps = atoll(argv[12]);
        for (int64_t s = 0; s < boot_steps; s++) {
            Trans tr = tm.t[q][tape_get(&tp, h)];
            if (!tr.defined) {
                fprintf(stderr, "FAIL: halted during boot at step %lld\n", (long long)s);
                return 1;
            }
            tape_set(&tp, h, tr.write);
            h += tr.dir;
            q = tr.next;
            tm_steps++;
        }
        if (q != root_state) {
            fprintf(stderr, "FAIL: after boot q=%d != root=%d\n", q, root_state);
            return 1;
        }
        frame_head = h;
    } else {
        build_canonical_frame(&tp, prog.ins[pc].path, prog.ins[pc].path_len,
                              regs, num_regs, win_width, 0);
    }

    char err[256];
    int64_t gate_dist = 0;
    if (!verify_frame(&tp, frame_head, num_regs, &prog, pc, regs, &gate_dist, err, sizeof(err))) {
        fprintf(stderr, "FAIL initial frame: %s\n", err);
        return 1;
    }

    int64_t rm_steps = 0;
    int halted = 0;
    const int64_t MAX_SUB_STEPS = 50000000LL;

    while (rm_steps < max_rm_steps) {
        const RMInstr *in = &prog.ins[pc];
        int tm_halted = 0;
        int64_t sub = 0;
        for (; sub < MAX_SUB_STEPS; sub++) {
            uint8_t b = tape_get(&tp, h);
            Trans tr = tm.t[q][b];
            tm_steps++;
            if (!tr.defined) { tm_halted = 1; break; }
            tape_set(&tp, h, tr.write);
            h += tr.dir;
            q = tr.next;
            if (q == root_state && h == frame_head) break;
        }
        if (!tm_halted && !(q == root_state && h == frame_head)) {
            fprintf(stderr, "FAIL: TM did not return to root within %lld steps at rm_step=%lld pc=%d\n",
                    (long long)MAX_SUB_STEPS, (long long)rm_steps, pc);
            return 1;
        }

        rm_steps++;
        if (in->kind == RM_HALT) {
            if (!tm_halted) {
                fprintf(stderr, "FAIL: expected TM halt at pc=%d, but TM continued\n", pc);
                return 1;
            }
            halted = 1;
            break;
        }
        if (tm_halted) {
            fprintf(stderr, "FAIL: unexpected TM halt at rm_step=%lld pc=%d\n",
                    (long long)rm_steps, pc);
            return 1;
        }
        if (in->kind == RM_JMP) {
            pc = in->nxt;
        } else if (in->kind == RM_INC) {
            regs[in->reg]++;
            pc = in->nxt;
        } else if (in->kind == RM_DEC) {
            if (regs[in->reg] > 0) {
                regs[in->reg]--;
                pc = in->nxt;
            } else {
                pc = in->zero;
            }
        }

        if (!verify_frame(&tp, frame_head, num_regs, &prog, pc, regs, &gate_dist, err, sizeof(err))) {
            fprintf(stderr, "FAIL lockstep at rm_step=%lld (tm_steps=%lld): %s\n",
                    (long long)rm_steps, (long long)tm_steps, err);
            return 1;
        }
    }

    printf("OK lockstep rm_steps=%lld tm_steps=%lld halted=%d final_pc=%d gate_dist=%lld regs=",
           (long long)rm_steps, (long long)tm_steps, halted, pc, (long long)gate_dist);
    for (int r = 0; r < num_regs; r++) {
        printf("%lld%s", (long long)regs[r], (r + 1 < num_regs) ? "," : "\n");
    }

    tape_free(&tp);
    free(prog.ins);
    free(prog.trie);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <blank|lockstep> ...\n", argv[0]);
        return 2;
    }
    if (strcmp(argv[1], "blank") == 0) return run_blank_mode(argc, argv);
    if (strcmp(argv[1], "lockstep") == 0) return run_lockstep_mode(argc, argv);
    fprintf(stderr, "Unknown mode: %s\n", argv[1]);
    return 2;
}
