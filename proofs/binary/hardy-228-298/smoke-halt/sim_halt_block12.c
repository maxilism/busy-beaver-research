/* sim_block16_c99.c: Exact bit-for-bit 12-bit-block (6-cell) precomputed-table binary TM simulator!
 * Precomputes exact transition outcome for EVERY (block_12bit, eval_state, dir) directly from `table.tbl`,
 * stopping at any exit from the 12-bit block, any entry into D0:0, any HALT, or any ESCAPE (< eval_off)!
 * 100% bit-for-bit identical to literal 1-step-at-a-time execution: exact single-step counts!
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLK_BITS 12
#define BLK_SIZE (1 << BLK_BITS)
#define BLK_MASK (BLK_SIZE - 1)
#define MAX_ST   1024
#define EVAL_N   51

typedef struct { uint8_t w; int8_t d; int16_t ns; } Trans;
typedef struct {
    uint16_t out_bits;
    int16_t  out_q;     /* evaluator-relative state 0..50, or -1 if HALT, or -2 if ESCAPE */
    int8_t   out_pos;   /* -1 (exited L), BLK_BITS (exited R), or 0..BLK_BITS-1 (stopped inside at D0/HALT/ESC) */
    uint8_t  stopped;   /* 1 if stopped inside (D0 / HALT / ESC / loop cap), 0 if exited L/R cleanly */
    uint16_t steps;
} BlkRes;

static Trans  T[MAX_ST][2];
static BlkRes MEMO[2][EVAL_N][BLK_SIZE]; /* [dir_idx: 0=enter_L(pos=0), 1=enter_R(pos=BLK_BITS-1)] */

static void precompute(int eval_off) {
    int d0 = eval_off + 6;
    for (int di = 0; di < 2; di++) {
        for (int eq = 0; eq < EVAL_N; eq++) {
            for (int b = 0; b < BLK_SIZE; b++) {
                uint16_t bits = (uint16_t)b;
                int st = eval_off + eq;
                int p = (di == 0) ? 0 : (BLK_BITS - 1);
                uint32_t steps = 0;
                int stopped = 0;
                while (steps < 60000) {
                    uint8_t sym = (uint8_t)((bits >> p) & 1);
                    Trans tr = T[st][sym];
                    if (tr.w != sym) bits ^= (uint16_t)(1u << p);
                    p += tr.d;
                    steps++;
                    int prev = st;
                    st = tr.ns;
                    if (st < 0 || st < eval_off || (st == d0 && prev != d0)) {
                        stopped = 1;
                        break;
                    }
                    if (p < 0 || p >= BLK_BITS) break;
                }
                if (steps >= 60000) stopped = 1;
                BlkRes r;
                r.out_bits = bits;
                r.out_q = (st < 0) ? -1 : ((st < eval_off) ? -2 : (int16_t)(st - eval_off));
                r.out_pos = (int8_t)p;
                r.stopped = (uint8_t)stopped;
                r.steps = (uint16_t)steps;
                MEMO[di][eq][b] = r;
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <table.tbl> <want_2bit.txt> <eval_offset> <target_returns> [start_at_d0=0|1]\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    int n_st = 0;
    if (!f || fscanf(f, "%d", &n_st) != 1) return 2;
    for (int i = 0; i < n_st; i++) {
        int w0, n0, w1, n1; char d0, d1;
        if (fscanf(f, "%d %c %d %d %c %d", &w0, &d0, &n0, &w1, &d1, &n1) != 6) return 2;
        T[i][0] = (Trans){(uint8_t)w0, (int8_t)(d0 == 'R' ? 1 : -1), (int16_t)n0};
        T[i][1] = (Trans){(uint8_t)w1, (int8_t)(d1 == 'R' ? 1 : -1), (int16_t)n1};
    }
    fclose(f);
    int eval_off = atoi(argv[3]);
    int target_ret = atoi(argv[4]);
    int start_d0 = (argc >= 6) ? atoi(argv[5]) : 0;

    FILE *wf = fopen(argv[2], "r");
    fseek(wf, 0, SEEK_END); long wl = ftell(wf); fseek(wf, 0, SEEK_SET);
    char *want = (char *)malloc((size_t)wl + 1);
    size_t nr = fread(want, 1, (size_t)wl, wf); fclose(wf);
    int64_t wlen = 0;
    for (size_t i = 0; i < nr; i++) if (want[i] == '0' || want[i] == '1') want[wlen++] = want[i];
    want[wlen] = '\0';

    precompute(eval_off);

    /* Flat block tape: 16M blocks = 192M bits (+/- 96M bits, 32 MB RAM) */
    const int64_t NB = 1 << 24;
    const int64_t BOFF = NB / 2;
    uint16_t *blks = (uint16_t *)calloc((size_t)NB, sizeof(uint16_t));
    if (!blks) return 2;

    uint64_t steps = 0, handoff_step = 0;
    int st = 0;
    int64_t pos = 0, handoff_head = 0;
    int d0 = eval_off + 6;

    if (start_d0) {
        st = d0; pos = 0;
        for (int64_t i = 0; i < wlen; i++) {
            if (want[i] == '1') {
                int64_t bi = i / BLK_BITS;
                int bit = (int)(i % BLK_BITS);
                blks[BOFF + bi] |= (uint16_t)(1u << bit);
            }
        }
    } else {
        /* Exact literal blank-tape run until D0:0! */
        int64_t min_p = 0, max_p = 0;
        while (1) {
            int64_t bi = (pos >= 0) ? (pos / BLK_BITS) : -((-pos + BLK_BITS - 1) / BLK_BITS);
            int bit = (int)(pos - bi * BLK_BITS);
            uint8_t sym = (uint8_t)((blks[BOFF + bi] >> bit) & 1);
            Trans tr = T[st][sym];
            if (tr.w != sym) blks[BOFF + bi] ^= (uint16_t)(1u << bit);
            pos += tr.d;
            if (pos < min_p) min_p = pos;
            if (pos > max_p) max_p = pos;
            steps++;
            int prev = st; st = tr.ns;
            if (st == d0 && prev != d0) {
                handoff_step = steps;
                handoff_head = pos;
                int64_t mis = 0, deb = 0;
                for (int64_t i = 0; i < wlen; i++) {
                    int64_t p = pos + i;
                    int64_t b2 = (p >= 0) ? (p / BLK_BITS) : -((-p + BLK_BITS - 1) / BLK_BITS);
                    int bt = (int)(p - b2 * BLK_BITS);
                    uint8_t g = (uint8_t)((blks[BOFF + b2] >> bt) & 1);
                    if (g != (uint8_t)(want[i] - '0')) mis++;
                }
                for (int64_t p = min_p; p <= max_p; p++) {
                    if (p >= pos && p < pos + wlen) continue;
                    int64_t b2 = (p >= 0) ? (p / BLK_BITS) : -((-p + BLK_BITS - 1) / BLK_BITS);
                    int bt = (int)(p - b2 * BLK_BITS);
                    if ((blks[BOFF + b2] >> bt) & 1) deb++;
                }
                printf("HANDOFF_D0 step=%llu head=%lld bits=%lld mismatches=%lld debris=%lld\n",
                       (unsigned long long)handoff_step, (long long)handoff_head, (long long)wlen,
                       (long long)mis, (long long)deb);
                fflush(stdout);
                if (mis || deb) return 1;
                break;
            }
        }
    }

    int fresh = 0;
    int64_t bi = (pos >= 0) ? (pos / BLK_BITS) : -((-pos + BLK_BITS - 1) / BLK_BITS);
    int bit = (int)(pos - bi * BLK_BITS);
    int last_dir = 1;

    while (fresh < target_ret) {
        /* If not cleanly at a block edge (or currently in D0), step 1-by-1 until we cross into a block edge with st != d0! */
        while (1) {
            uint8_t sym = (uint8_t)((blks[BOFF + bi] >> bit) & 1);
            Trans tr = T[st][sym];
            if (tr.w != sym) blks[BOFF + bi] ^= (uint16_t)(1u << bit);
            bit += tr.d;
            last_dir = tr.d;
            steps++;
            int crossed = 0;
            if (bit < 0) { bi--; bit = BLK_BITS - 1; crossed = 1; }
            else if (bit >= BLK_BITS) { bi++; bit = 0; crossed = 1; }
            int prev = st; st = tr.ns;
            if (st < 0) {
                printf("HALT_CLEAN step=%llu post=%llu fresh_returns=%d head=%lld escapes=0\n",
                       (unsigned long long)steps, (unsigned long long)(steps - handoff_step), fresh,
                       (long long)(bi * BLK_BITS + bit));
                return 0;
            }
            if (st < eval_off) {
                fprintf(stderr, "ESCAPE st=%d at step=%llu\n", st, (unsigned long long)steps);
                return 1;
            }
            if (st == d0 && prev != d0) {
                fresh++;
                if (fresh <= 5 || (fresh % 10 == 0) || fresh == 132 || fresh == target_ret) {
                    printf("RETURN #%d step=%llu (post=%llu) head=%lld escapes=0\n",
                           fresh, (unsigned long long)steps, (unsigned long long)(steps - handoff_step),
                           (long long)(bi * BLK_BITS + bit));
                    fflush(stdout);
                }
                if (fresh >= target_ret) break;
            }
            if (crossed && st != d0) break;
        }
        if (fresh >= target_ret) break;

        /* Fast 12-bit block loop! */
        int di = (last_dir == 1) ? 0 : 1;
        int eq = st - eval_off;
        while (1) {
            if (BOFF + bi < 4 || BOFF + bi >= NB - 4) { fprintf(stderr, "TAPE_BOUNDS bi=%lld\n", (long long)bi); return 2; }
            BlkRes r = MEMO[di][eq][blks[BOFF + bi]];
            blks[BOFF + bi] = r.out_bits;
            steps += r.steps;
            if (!r.stopped) {
                eq = r.out_q;
                if (r.out_pos < 0) { bi--; di = 1; }
                else { bi++; di = 0; }
            } else {
                if (r.out_q == -1) {
                    printf("HALT_CLEAN step=%llu post=%llu fresh_returns=%d head=%lld escapes=0\n",
                           (unsigned long long)steps, (unsigned long long)(steps - handoff_step), fresh,
                           (long long)(bi * BLK_BITS + r.out_pos));
                    return 0;
                }
                if (r.out_q < 0) {
                    fprintf(stderr, "ESCAPE out_q=%d at step=%llu\n", r.out_q, (unsigned long long)steps);
                    return 1;
                }
                st = eval_off + r.out_q;
                bit = r.out_pos;
                if (bit < 0) { bi--; bit = BLK_BITS - 1; }
                else if (bit >= BLK_BITS) { bi++; bit = 0; }
                if (st == d0) {
                    fresh++;
                    if (fresh <= 5 || (fresh % 10 == 0) || fresh == 132 || fresh == target_ret) {
                        printf("RETURN #%d step=%llu (post=%llu) head=%lld escapes=0\n",
                               fresh, (unsigned long long)steps, (unsigned long long)(steps - handoff_step),
                               (long long)(bi * BLK_BITS + bit));
                        fflush(stdout);
                    }
                }
                break;
            }
        }
    }
    printf("PASS_BLOCK12 target=%d final_step=%llu post=%llu escapes=0\n",
           fresh, (unsigned long long)steps, (unsigned long long)(steps - handoff_step));
    free(blks); free(want);
    return 0;
}
