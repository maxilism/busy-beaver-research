/* Pure ISO C99 literal single-step Turing machine simulator, lockstep equivalence
 * verifier, and negative control runner for Multicolor Laver Table Yarn (LTY).
 *
 * ZERO memoization, ZERO block acceleration, ZERO shortcutting.
 * Compile: gcc -std=c99 -O3 -Wall -Wextra -Werror -o replay replay.c
 */
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_STATES 512
#define MAX_SYMS   4
#define HALT_STATE (-1)

typedef struct {
    uint8_t w;
    int8_t d;
    int16_t nxt;
} Arm;

typedef struct {
    int n_states;
    int alphabet;
    Arm tr[MAX_STATES][MAX_SYMS];
} Machine;

static int parse_any_table(const char *path, Machine *m) {
    FILE *f = fopen(path, "r");
    if (!f) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return 0;
    }
    m->n_states = 0;
    m->alphabet = 0;
    char line[512];
    while (fgets(line, sizeof(line), f)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0') continue;
        int row_idx = 0;
        int off = 0;
        if (sscanf(p, "%d%n", &row_idx, &off) != 1 || row_idx != m->n_states + 1) {
            fprintf(stderr, "ERROR: bad row header in %s: %s\n", path, line);
            fclose(f);
            return 0;
        }
        p += off;
        int a = 0;
        while (*p) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '\0') break;
            if (a >= MAX_SYMS) {
                fprintf(stderr, "ERROR: too many symbols in %s\n", path);
                fclose(f);
                return 0;
            }
            int w = -1, dest = -1;
            char dir = 0;
            int nch = 0;
            if (sscanf(p, "%d%c%d%n", &w, &dir, &dest, &nch) != 3 ||
                w < 0 || w >= MAX_SYMS || (dir != 'L' && dir != 'R') || dest < 0) {
                fprintf(stderr, "ERROR: bad arm in %s: %s\n", path, p);
                fclose(f);
                return 0;
            }
            m->tr[m->n_states][a].w = (uint8_t)w;
            m->tr[m->n_states][a].d = (int8_t)(dir == 'R' ? 1 : -1);
            m->tr[m->n_states][a].nxt = (int16_t)(dest - 1);
            a++;
            p += nch;
        }
        if (m->alphabet == 0) m->alphabet = a;
        if (a != m->alphabet || m->n_states >= MAX_STATES) {
            fprintf(stderr, "ERROR: row width/state overflow in %s\n", path);
            fclose(f);
            return 0;
        }
        m->n_states++;
    }
    fclose(f);
    return m->n_states > 0 && m->alphabet >= 2;
}

static uint64_t hash_tape(const uint8_t *tape, int lo, int hi, uint64_t counts[MAX_SYMS]) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (int k = 0; k < MAX_SYMS; k++) counts[k] = 0;
    int first = -1, last = -1;
    for (int i = lo; i <= hi; i++) {
        if (tape[i] != 0) {
            if (first < 0) first = i;
            last = i;
        }
    }
    if (first < 0) return h;
    for (int i = first; i <= last; i++) {
        uint8_t v = tape[i];
        counts[v]++;
        h ^= (uint64_t)v;
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static void print_tape_word(const uint8_t *tape, int lo, int hi) {
    int first = -1, last = -1;
    for (int i = lo; i <= hi; i++) {
        if (tape[i] != 0) {
            if (first < 0) first = i;
            last = i;
        }
    }
    if (first < 0) { printf("(empty)"); return; }
    for (int i = first; i <= last; i++) putchar('0' + tape[i]);
}

static int run_raw(const char *tm_path, uint64_t max_steps, int halt_only, int mut_q, int mut_a, const uint64_t *check_steps, int n_checks) {
    Machine m;
    if (!parse_any_table(tm_path, &m)) return 2;
    if (mut_q >= 0 && mut_a >= 0) {
        /* Negative control: mutate 1 live transition direction! */
        m.tr[mut_q][mut_a].d = (int8_t)(-m.tr[mut_q][mut_a].d);
        printf("NEG_CONTROL: flipped dir of state %d sym %d\n", mut_q + 1, mut_a);
    }

    const int TAPE_LEN = 262144;
    const int ORIGIN = TAPE_LEN / 2;
    uint8_t *tape = (uint8_t *)calloc((size_t)TAPE_LEN, 1);
    if (!tape) return 3;
    int head = ORIGIN, lo = ORIGIN, hi = ORIGIN;
    int state = 0;
    uint64_t step = 0;
    int chk_idx = 0;

    while (step < max_steps && state != HALT_STATE) {
        if (chk_idx < n_checks && step == check_steps[chk_idx]) {
            uint64_t cnt[MAX_SYMS];
            uint64_t h = hash_tape(tape, lo, hi, cnt);
            printf("RAW_CHK step=%llu state=%d head=%d span=[%d..%d] cnt=%llu,%llu,%llu,%llu fnv64=%016llx\n",
                   (unsigned long long)step, state + 1, head - ORIGIN, lo - ORIGIN, hi - ORIGIN,
                   (unsigned long long)cnt[0], (unsigned long long)cnt[1],
                   (unsigned long long)cnt[2], (unsigned long long)cnt[3],
                   (unsigned long long)h);
            fflush(stdout);
            chk_idx++;
        }
        uint8_t sym = tape[head];
        Arm tr = m.tr[state][sym];
        tape[head] = tr.w;
        head += tr.d;
        if (head < lo) lo = head;
        if (head > hi) hi = head;
        if (head <= 4 || head >= TAPE_LEN - 5) {
            fprintf(stderr, "ERROR: tape overflow at step %llu\n", (unsigned long long)step);
            free(tape);
            return 4;
        }
        state = tr.nxt;
        step++;
    }

    uint64_t cnt[MAX_SYMS];
    uint64_t h = hash_tape(tape, lo, hi, cnt);
    printf("RAW_END halted=%d step=%llu state=%d head=%d span=[%d..%d] cnt=%llu,%llu,%llu,%llu fnv64=%016llx",
           state == HALT_STATE ? 1 : 0, (unsigned long long)step,
           state == HALT_STATE ? 0 : state + 1, head - ORIGIN, lo - ORIGIN, hi - ORIGIN,
           (unsigned long long)cnt[0], (unsigned long long)cnt[1],
           (unsigned long long)cnt[2], (unsigned long long)cnt[3],
           (unsigned long long)h);
    if (halt_only && hi - lo < 256) {
        printf(" word=");
        print_tape_word(tape, lo, hi);
    }
    printf("\n");
    free(tape);
    return 0;
}

static int run_lockstep(
    const char *src_path, const char *tgt_path, const char *meta_path,
    uint64_t max_steps, const char *root_states_csv, int root_sym, int stop_on_r2_w64
) {
    Machine src, tgt;
    if (!parse_any_table(src_path, &src)) return 2;
    if (!parse_any_table(tgt_path, &tgt)) return 2;
    if (src.alphabet != tgt.alphabet) {
        fprintf(stderr, "ERROR: alphabet mismatch\n");
        return 2;
    }

    uint8_t is_root[MAX_STATES];
    memset(is_root, 0, sizeof(is_root));
    {
        const char *rp = root_states_csv;
        while (*rp) {
            int rs = (int)strtol(rp, (char **)&rp, 10);
            if (rs >= 0 && rs < MAX_STATES) is_root[rs] = 1;
            if (*rp == ',') rp++;
        }
    }

    FILE *mf = fopen(meta_path, "r");
    if (!mf) { fprintf(stderr, "ERROR: cannot open meta %s\n", meta_path); return 2; }
    int n_src = 0, n_halts = 0;
    if (fscanf(mf, "%d %d", &n_src, &n_halts) != 2 || n_src != src.n_states || n_halts < 1 || n_halts > 16) {
        fprintf(stderr, "ERROR: bad meta header\n");
        fclose(mf); return 2;
    }
    int halt_q[16], halt_a[16];
    for (int i = 0; i < n_halts; i++) {
        if (fscanf(mf, "%d %d", &halt_q[i], &halt_a[i]) != 2) { fclose(mf); return 2; }
    }
    int mapping[MAX_STATES];
    uint8_t src_masks[MAX_STATES];
    for (int i = 0; i < n_src; i++) {
        int mp, mk;
        if (fscanf(mf, "%d %d", &mp, &mk) != 2) { fclose(mf); return 2; }
        mapping[i] = mp;
        src_masks[i] = (uint8_t)mk;
    }
    fclose(mf);

    const int TAPE_LEN = 262144;
    const int ORIGIN = TAPE_LEN / 2;
    uint8_t *stape = (uint8_t *)calloc((size_t)TAPE_LEN, 1);
    uint8_t *ptape = (uint8_t *)calloc((size_t)TAPE_LEN, 1);
    if (!stape || !ptape) return 3;

    int sh = ORIGIN, ph = ORIGIN, lo = ORIGIN, hi = ORIGIN;
    int ss = 0, ps = 0;
    uint64_t step = 0;
    int root_count = 0;
    int hit_r2_w64 = 0;

    while (step < max_steps && ss != HALT_STATE) {
        if (ps != mapping[ss] || ph != sh) {
            fprintf(stderr, "LOCKSTEP MISMATCH at step %llu: ss=%d map=%d ps=%d sh=%d ph=%d\n",
                    (unsigned long long)step, ss + 1, mapping[ss] + 1, ps + 1, sh - ORIGIN, ph - ORIGIN);
            free(stape); free(ptape);
            return 5;
        }
        uint8_t ssym = stape[sh];
        if (!((src_masks[ss] >> ssym) & 1)) {
            fprintf(stderr, "UNDECLARED ARM FIRED at step %llu: ss=%d sym=%u\n",
                    (unsigned long long)step, ss + 1, (unsigned)ssym);
            free(stape); free(ptape);
            return 6;
        }
        /* Detect root entry on logical tape! */
        if (is_root[ss] && ssym == (uint8_t)root_sym && stape[sh - 1] == 0) {
            int wlen = 0;
            while (stape[sh + wlen] == (uint8_t)root_sym) wlen++;
            if (wlen >= 7 && stape[sh + wlen] == 1) {
                /* Verify zero debris strictly west of sh */
                int debris = 0;
                for (int k = lo; k < sh; k++) if (stape[k] != 0) debris++;
                /* Parse trial + 0 + master */
                int W = wlen + 1;
                /* Count i (3^{i-1} in K=4 or 1^i in K=3) and qlen (1^{qlen} or 2^{qlen}) */
                int i_val = 0, qlen = 0;
                if (src.alphabet == 4) {
                    int p = sh + wlen + 1; /* after guard 1 */
                    int r3 = 0;
                    while (stape[p] == 3) { r3++; p++; }
                    i_val = r3 + 1;
                    int r1 = 0;
                    while (stape[p] == 1) { r1++; p++; }
                    qlen = r1;
                } else {
                    int p = sh + wlen;
                    int r1 = 0;
                    while (stape[p] == 1) { r1++; p++; }
                    i_val = r1;
                    int r2 = 0;
                    while (stape[p] == 2) { r2++; p++; }
                    qlen = r2;
                }
                uint64_t cnt[MAX_SYMS];
                uint64_t phash = hash_tape(ptape, lo, hi, cnt);
                root_count++;
                printf("ROOT #%d step=%llu W=%d qlen=%d i=%d debris=%d pstate=%d head=%d span=[%d..%d] p_fnv64=%016llx\n",
                       root_count, (unsigned long long)step, W, qlen, i_val, debris,
                       ps + 1, ph - ORIGIN, lo - ORIGIN, hi - ORIGIN, (unsigned long long)phash);
                fflush(stdout);
                if (debris != 0) {
                    fprintf(stderr, "ERROR: non-zero debris=%d at root #%d\n", debris, root_count);
                    free(stape); free(ptape);
                    return 7;
                }
                if (stop_on_r2_w64 && i_val >= 2 && W >= 64) {
                    hit_r2_w64 = 1;
                    break;
                }
            }
        }

        Arm str = src.tr[ss][ssym];
        uint8_t psym = ptape[ph];
        Arm ptr = tgt.tr[ps][psym];
        if (str.d != ptr.d || (str.nxt == HALT_STATE) != (ptr.nxt == HALT_STATE)) {
            fprintf(stderr, "STEP ACTION MISMATCH at step %llu\n", (unsigned long long)step);
            free(stape); free(ptape);
            return 8;
        }
        if (str.nxt == HALT_STATE) {
            int ok_halt = 0;
            for (int hi_i = 0; hi_i < n_halts; hi_i++) {
                if (ss == halt_q[hi_i] && (int)ssym == halt_a[hi_i]) { ok_halt = 1; break; }
            }
            if (!ok_halt) {
                fprintf(stderr, "UNEXPECTED HALT at step %llu (%d, %u)\n",
                        (unsigned long long)step, ss + 1, (unsigned)ssym);
                free(stape); free(ptape);
                return 9;
            }
        }
        stape[sh] = str.w;
        ptape[ph] = ptr.w;
        sh += str.d;
        ph += ptr.d;
        if (sh < lo) lo = sh;
        if (sh > hi) hi = sh;
        if (sh <= 4 || sh >= TAPE_LEN - 5) {
            fprintf(stderr, "ERROR: tape overflow at step %llu\n", (unsigned long long)step);
            free(stape); free(ptape);
            return 4;
        }
        ss = str.nxt;
        ps = ptr.nxt;
        step++;
    }

    uint64_t cnt[MAX_SYMS];
    uint64_t phash = hash_tape(ptape, lo, hi, cnt);
    printf("LOCKSTEP_END ok=1 hit_r2_w64=%d roots=%d halted=%d step=%llu pstate=%d head=%d p_fnv64=%016llx\n",
           hit_r2_w64, root_count, ss == HALT_STATE ? 1 : 0, (unsigned long long)step,
           ps == HALT_STATE ? 0 : ps + 1, ph - ORIGIN, (unsigned long long)phash);
    free(stape);
    free(ptape);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage:\n  %s raw <tm> <max_steps> [chk_step ...]\n  %s halt <tm> <max_steps>\n  %s neg <tm> <max_steps> <mut_q_1idx> <mut_a> [chk_step ...]\n  %s lockstep <src> <tgt> <meta> <max_steps> <root_q_0idx> <root_sym> <stop_r2_w64>\n",
                argv[0], argv[0], argv[0], argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "raw") == 0) {
        uint64_t max_steps = strtoull(argv[3], NULL, 10);
        uint64_t chks[64];
        int nc = 0;
        for (int i = 4; i < argc && nc < 64; i++) chks[nc++] = strtoull(argv[i], NULL, 10);
        return run_raw(argv[2], max_steps, 0, -1, -1, chks, nc);
    } else if (strcmp(argv[1], "halt") == 0) {
        uint64_t max_steps = strtoull(argv[3], NULL, 10);
        return run_raw(argv[2], max_steps, 1, -1, -1, NULL, 0);
    } else if (strcmp(argv[1], "neg") == 0) {
        uint64_t max_steps = strtoull(argv[3], NULL, 10);
        int mq = atoi(argv[4]) - 1;
        int ma = atoi(argv[5]);
        uint64_t chks[64];
        int nc = 0;
        for (int i = 6; i < argc && nc < 64; i++) chks[nc++] = strtoull(argv[i], NULL, 10);
        return run_raw(argv[2], max_steps, 0, mq, ma, chks, nc);
    } else if (strcmp(argv[1], "lockstep") == 0) {
        uint64_t max_steps = strtoull(argv[5], NULL, 10);
        int rsym = atoi(argv[7]);
        int stop64 = atoi(argv[8]);
        return run_lockstep(argv[2], argv[3], argv[4], max_steps, argv[6], rsym, stop64);
    }
    return 1;
}
