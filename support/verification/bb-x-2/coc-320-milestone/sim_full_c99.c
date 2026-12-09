/* sim_full_c99.c: Standalone literal C99 binary TM verifier for DAG-DFS v5 + Delta_2_EFB v8 c3!
 *
 * Usage:
 *   ./sim_full_c99 <table.tbl> <want_2bit.txt> <eval_offset> <target_returns> [max_steps_billions]
 *
 * table.tbl format:
 *   Line 1: N_STATES
 *   Lines 2..N_STATES+1: w0 d0 ns0 w1 d1 ns1   (d in {'L','R'}, ns = -1 for HALT 'Z')
 *
 * Checks (ALL 100% literal, bit-for-bit, zero shortcuts!):
 *   1. Starts from blank tape 0^inf, state = 0, head = 0.
 *   2. Verifies 1RB-TNF (`rows[0][0] == (1, R, 1)`).
 *   3. Records first entry into evaluator (`st >= eval_offset`).
 *   4. Verifies `0` escapes (`st < eval_offset` never occurs after first eval entry!).
 *   5. At first arrival at `D0:0` (`eval_offset + 6`), verifies:
 *        - Exact bit-for-bit match of tape[head .. head + L - 1] == want_2bit,
 *        - ZERO 1-bits anywhere outside [head .. head + L - 1] across entire visited span!
 *   6. Continues literal simulation until `fresh_d0_returns >= target_returns` (counting BOTH
 *      all `prev != D0 && st == D0` returns AND `q41->D0` / `q7->D0` breakdown) or HALT!
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_STATES 1024

typedef struct {
    uint8_t w;
    int8_t  d;
    int16_t ns;
} Trans;

static Trans T[MAX_STATES][2];

/* Dynamic flat byte tape centered at `center` (fast O(1) array indexing, auto-grows if needed) */
static uint8_t *tape = NULL;
static int64_t  tape_cap = 0;
static int64_t  tape_off = 0; /* logical pos -> tape[pos + tape_off] */

static void tape_init(int64_t cap) {
    tape = (uint8_t *)calloc((size_t)cap, 1);
    if (!tape) { fprintf(stderr, "OOM tape\n"); exit(2); }
    tape_cap = cap;
    tape_off = cap / 2;
}

static void tape_grow(int64_t need_pos) {
    int64_t new_cap = tape_cap * 2;
    int64_t shift = (need_pos + tape_off < 0) ? tape_cap : 0;
    uint8_t *nt = (uint8_t *)calloc((size_t)new_cap, 1);
    if (!nt) { fprintf(stderr, "OOM grow\n"); exit(2); }
    memcpy(nt + shift, tape, (size_t)tape_cap);
    free(tape);
    tape = nt;
    tape_cap = new_cap;
    tape_off += shift;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <table.tbl> <want_2bit.txt> <eval_offset> <target_returns> [max_steps_billions]\n", argv[0]);
        return 2;
    }
    const char *tm_path = argv[1];
    const char *want_path = argv[2];
    int eval_off = atoi(argv[3]);
    int target_ret = atoi(argv[4]);
    uint64_t max_steps = (argc >= 6) ? (uint64_t)strtoull(argv[5], NULL, 10) * 1000000000ULL : 100000000000ULL;

    FILE *f = fopen(tm_path, "r");
    if (!f) { perror(tm_path); return 2; }
    int n_states = 0;
    if (fscanf(f, "%d", &n_states) != 1 || n_states <= 0 || n_states > MAX_STATES) {
        fprintf(stderr, "Bad n_states\n"); return 2;
    }
    for (int i = 0; i < n_states; i++) {
        int w0, ns0, w1, ns1;
        char d0, d1;
        if (fscanf(f, "%d %c %d %d %c %d", &w0, &d0, &ns0, &w1, &d1, &ns1) != 6) {
            fprintf(stderr, "Bad row %d\n", i); return 2;
        }
        T[i][0].w = (uint8_t)w0; T[i][0].d = (d0 == 'R') ? 1 : -1; T[i][0].ns = (int16_t)ns0;
        T[i][1].w = (uint8_t)w1; T[i][1].d = (d1 == 'R') ? 1 : -1; T[i][1].ns = (int16_t)ns1;
    }
    fclose(f);

    if (!(T[0][0].w == 1 && T[0][0].d == 1 && T[0][0].ns == 1)) {
        fprintf(stderr, "FAIL: not 1RB-TNF! rows[0][0]=(%d,%d,%d)\n", T[0][0].w, T[0][0].d, T[0][0].ns);
        return 1;
    }

    FILE *wf = fopen(want_path, "r");
    if (!wf) { perror(want_path); return 2; }
    fseek(wf, 0, SEEK_END);
    long wlen_raw = ftell(wf);
    fseek(wf, 0, SEEK_SET);
    char *want = (char *)malloc((size_t)wlen_raw + 1);
    if (!want) return 2;
    size_t nread = fread(want, 1, (size_t)wlen_raw, wf);
    fclose(wf);
    int64_t want_len = 0;
    for (size_t i = 0; i < nread; i++) {
        if (want[i] == '0' || want[i] == '1') want[want_len++] = want[i];
    }
    want[want_len] = '\0';

    tape_init(1 << 24); /* 16 MiB initial tape (grows automatically if needed) */

    int st = 0;
    int64_t pos = 0;
    int64_t min_vis = 0, max_vis = 0;
    int d0_state = eval_off + 6;
    int q41_state = eval_off + 41;
    int q7_state = eval_off + 7;

    int entered_eval = 0;
    uint64_t first_eval_step = 0;
    int first_eval_q = -1;
    int64_t first_eval_pos = 0;

    int got_handoff = 0;
    uint64_t handoff_step = 0;
    int64_t handoff_pos = 0;

    int fresh_returns = 0;
    int ret_q41 = 0, ret_q7 = 0;
    uint64_t escapes = 0;

    uint64_t step = 0;
    for (step = 1; step <= max_steps; step++) {
        int64_t idx = pos + tape_off;
        if (idx < 16 || idx >= tape_cap - 16) {
            tape_grow(pos);
            idx = pos + tape_off;
        }
        uint8_t sym = tape[idx];
        Trans tr = T[st][sym];
        tape[idx] = tr.w;
        pos += tr.d;
        if (pos < min_vis) min_vis = pos;
        if (pos > max_vis) max_vis = pos;

        int prev_st = st;
        int ns = tr.ns;
        if (ns < 0) {
            printf("HALT at step=%llu pos=%lld handoff=%d fresh_returns=%d (q41=%d q7=%d) escapes=%llu\n",
                   (unsigned long long)step, (long long)pos, got_handoff, fresh_returns, ret_q41, ret_q7,
                   (unsigned long long)escapes);
            free(tape); free(want);
            return (got_handoff && escapes == 0) ? 0 : 1;
        }
        st = ns;

        if (!entered_eval && st >= eval_off) {
            entered_eval = 1;
            first_eval_step = step;
            first_eval_q = st - eval_off;
            first_eval_pos = pos;
            printf("EVAL_ENTRY step=%llu q_eval=%d pos=%lld\n",
                   (unsigned long long)first_eval_step, first_eval_q, (long long)first_eval_pos);
            fflush(stdout);
        } else if (entered_eval && st < eval_off) {
            escapes++;
            fprintf(stderr, "ESCAPE at step=%llu st=%d (prev=%d)!\n", (unsigned long long)step, st, prev_st);
            free(tape); free(want);
            return 1;
        }

        if (st == d0_state && prev_st != d0_state) {
            if (!got_handoff) {
                got_handoff = 1;
                handoff_step = step;
                handoff_pos = pos;
                /* Exact bit-for-bit verification of [pos .. pos + want_len - 1] AND zero debris outside! */
                int64_t mismatches = 0, debris = 0;
                for (int64_t i = 0; i < want_len; i++) {
                    int64_t p = pos + i;
                    uint8_t got = (p + tape_off >= 0 && p + tape_off < tape_cap) ? tape[p + tape_off] : 0;
                    if (got != (uint8_t)(want[i] - '0')) mismatches++;
                }
                for (int64_t p = min_vis; p <= max_vis; p++) {
                    if (p >= pos && p < pos + want_len) continue;
                    if (tape[p + tape_off] != 0) debris++;
                }
                printf("HANDOFF_D0 step=%llu state=%d (eval+6) head=%lld bits=%lld mismatches=%lld debris=%lld span=[%lld,%lld]\n",
                       (unsigned long long)handoff_step, st, (long long)handoff_pos, (long long)want_len,
                       (long long)mismatches, (long long)debris, (long long)min_vis, (long long)max_vis);
                fflush(stdout);
                if (mismatches != 0 || debris != 0) {
                    fprintf(stderr, "HANDOFF VERIFICATION FAILED!\n");
                    free(tape); free(want);
                    return 1;
                }
                if (target_ret == 0) {
                    printf("PASS_HANDOFF_ONLY\n");
                    free(tape); free(want);
                    return 0;
                }
            } else {
                fresh_returns++;
                if (prev_st == q41_state) ret_q41++;
                else if (prev_st == q7_state) ret_q7++;
                if (fresh_returns == 1 || fresh_returns == 10 || fresh_returns == 50 ||
                    fresh_returns == 132 || fresh_returns == target_ret || (fresh_returns % 50 == 0)) {
                    printf("RETURN #%d step=%llu (post_handoff=%llu) from_q=%d head=%lld (q41=%d q7=%d) escapes=%llu\n",
                           fresh_returns, (unsigned long long)step, (unsigned long long)(step - handoff_step),
                           prev_st - eval_off, (long long)pos, ret_q41, ret_q7, (unsigned long long)escapes);
                    fflush(stdout);
                }
                if (fresh_returns >= target_ret) {
                    printf("PASS_FULL n_states=%d eval_off=%d handoff_step=%llu handoff_head=%lld ret_target=%d ret_step=%llu q41=%d q7=%d escapes=%llu\n",
                           n_states, eval_off, (unsigned long long)handoff_step, (long long)handoff_pos,
                           fresh_returns, (unsigned long long)step, ret_q41, ret_q7, (unsigned long long)escapes);
                    free(tape); free(want);
                    return 0;
                }
            }
        }
    }

    fprintf(stderr, "TIMEOUT after %llu steps (handoff=%d fresh_returns=%d)\n",
            (unsigned long long)max_steps, got_handoff, fresh_returns);
    free(tape); free(want);
    return 1;
}
