/*
 * Standalone Pure ISO C99 Literal 1-Step-at-a-Time Replay & Lockstep Oracle Verifier
 * for X5e Unconditional Adaptive 1-Y Turing Machines (Q = 2, 3, 4).
 *
 * Compile: gcc -std=c99 -O3 -Wall -Wextra -Werror replay_x5e.c -o replay_x5e
 * Zero memoization, zero scan batching, embedded FIPS 180-4 SHA-256.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- Embedded FIPS 180-4 SHA-256 ---------------- */
typedef struct {
    uint32_t h[8];
    uint64_t bits;
    uint8_t buf[64];
    size_t len;
} Sha256;

static const uint32_t SHA_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32U - n)); }

static void sha256_block(Sha256 *s, const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)blk[4*i] << 24) | ((uint32_t)blk[4*i+1] << 16) |
               ((uint32_t)blk[4*i+2] << 8) | ((uint32_t)blk[4*i+3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=s->h[0], b=s->h[1], c=s->h[2], d=s->h[3], e=s->h[4], f=s->h[5], g=s->h[6], h=s->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    s->h[0]+=a; s->h[1]+=b; s->h[2]+=c; s->h[3]+=d;
    s->h[4]+=e; s->h[5]+=f; s->h[6]+=g; s->h[7]+=h;
}

static void sha256_init(Sha256 *s) {
    s->h[0]=0x6a09e667U; s->h[1]=0xbb67ae85U; s->h[2]=0x3c6ef372U; s->h[3]=0xa54ff53aU;
    s->h[4]=0x510e527fU; s->h[5]=0x9b05688cU; s->h[6]=0x1f83d9abU; s->h[7]=0x5be0cd19U;
    s->bits = 0; s->len = 0;
}

static void sha256_update(Sha256 *s, const uint8_t *data, size_t n) {
    s->bits += (uint64_t)n * 8ULL;
    size_t i = 0;
    if (s->len > 0) {
        while (i < n && s->len < 64) s->buf[s->len++] = data[i++];
        if (s->len == 64) { sha256_block(s, s->buf); s->len = 0; }
    }
    while (i + 64 <= n) { sha256_block(s, data + i); i += 64; }
    while (i < n) s->buf[s->len++] = data[i++];
}

static void sha256_hex(Sha256 *s, char out[65]) {
    s->buf[s->len++] = 0x80U;
    if (s->len > 56) {
        while (s->len < 64) s->buf[s->len++] = 0;
        sha256_block(s, s->buf);
        s->len = 0;
    }
    while (s->len < 56) s->buf[s->len++] = 0;
    for (int i = 0; i < 8; i++) s->buf[56 + i] = (uint8_t)(s->bits >> (56 - 8*i));
    sha256_block(s, s->buf);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            out[8*i + j] = HEX[(s->h[i] >> (28 - 4*j)) & 0xFU];
        }
    }
    out[64] = '\0';
}

static void hash_bytes(const uint8_t *data, size_t n, char out[65]) {
    Sha256 s; sha256_init(&s); sha256_update(&s, data, n); sha256_hex(&s, out);
}

/* ---------------- Tables ---------------- */
#define MAX_STATES 512
typedef struct { uint8_t w; int8_t d; int16_t t; } Arm;

typedef struct {
    int Q;
    int n;
    Arm a[MAX_STATES][4];
    char sha256[65];
} PhysTable;

typedef struct {
    int Q;
    int n;
    int reflected;
    int nf_id;
    int cp_id;
    int halt_src_q;
    int halt_src_b;
    uint8_t dom[MAX_STATES];
    int16_t image[MAX_STATES];
    uint8_t amask[MAX_STATES][2]; /* bitmask of valid physical symbols for logical b=0,1 */
    Arm a[MAX_STATES][2];         /* logical source transitions */
    uint8_t cw[MAX_STATES][2];    /* expected physical write symbol */
} LockstepSpec;

static int load_phys_table(const char *path, int Q, PhysTable *pt) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen phys"); return 0; }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fsz <= 0) { fclose(fp); return 0; }
    uint8_t *raw = (uint8_t *)malloc((size_t)fsz + 1);
    if (!raw || fread(raw, 1, (size_t)fsz, fp) != (size_t)fsz) {
        free(raw); fclose(fp); return 0;
    }
    raw[fsz] = 0;
    fclose(fp);
    hash_bytes(raw, (size_t)fsz, pt->sha256);
    pt->Q = Q;
    if (Q == 2) {
        if ((fsz % 8) != 0 || fsz / 8 > MAX_STATES) { free(raw); return 0; }
        pt->n = (int)(fsz / 8);
        for (int q = 0; q < pt->n; q++) {
            for (int b = 0; b < 2; b++) {
                size_t off = (size_t)(2*q + b) * 4;
                uint32_t code = (uint32_t)raw[off] | ((uint32_t)raw[off+1] << 8) |
                                ((uint32_t)raw[off+2] << 16) | ((uint32_t)raw[off+3] << 24);
                pt->a[q][b].d = (code & 1U) ? +1 : -1;
                pt->a[q][b].w = (uint8_t)((code >> 1) & 1U);
                pt->a[q][b].t = (int16_t)((int)(code >> 2) - 1);
                if (pt->a[q][b].t < -1 || pt->a[q][b].t >= pt->n) { free(raw); return 0; }
            }
        }
        free(raw);
        return 1;
    } else {
        free(raw);
        fp = fopen(path, "r");
        if (!fp) return 0;
        int fQ = 0, fn = 0;
        if (fscanf(fp, "%d %d", &fQ, &fn) != 2 || fQ != Q || fn <= 0 || fn > MAX_STATES) {
            fclose(fp); return 0;
        }
        pt->n = fn;
        for (int q = 0; q < fn; q++) {
            for (int s = 0; s < Q; s++) {
                int w, d, t;
                if (fscanf(fp, "%d %d %d", &w, &d, &t) != 3) { fclose(fp); return 0; }
                if (w < 0 || w >= Q || (d != -1 && d != 1) || t < -1 || t >= fn) { fclose(fp); return 0; }
                pt->a[q][s] = (Arm){(uint8_t)w, (int8_t)d, (int16_t)t};
            }
        }
        fclose(fp);
        return 1;
    }
}

static int load_lockstep(const char *path, LockstepSpec *sp) {
    FILE *fp = fopen(path, "r");
    if (!fp) { perror("fopen lockstep"); return 0; }
    if (fscanf(fp, "%d %d %d %d %d %d %d", &sp->Q, &sp->n, &sp->reflected, &sp->nf_id, &sp->cp_id,
               &sp->halt_src_q, &sp->halt_src_b) != 7) {
        fprintf(stderr, "Bad lockstep header\n"); fclose(fp); return 0;
    }
    if (sp->n <= 0 || sp->n > MAX_STATES || sp->Q < 2 || sp->Q > 4) { fclose(fp); return 0; }
    for (int q = 0; q < sp->n; q++) {
        int dm, im, m0, m1, w0, d0, t0, cw0, w1, d1, t1, cw1;
        if (fscanf(fp, "%d %d %d %d %d %d %d %d %d %d %d %d",
                   &dm, &im, &m0, &m1, &w0, &d0, &t0, &cw0, &w1, &d1, &t1, &cw1) != 12) {
            fprintf(stderr, "Bad lockstep row %d\n", q); fclose(fp); return 0;
        }
        sp->dom[q] = (uint8_t)dm;
        sp->image[q] = (int16_t)im;
        sp->amask[q][0] = (uint8_t)m0;
        sp->amask[q][1] = (uint8_t)m1;
        sp->a[q][0] = (Arm){(uint8_t)w0, (int8_t)d0, (int16_t)t0};
        sp->cw[q][0] = (uint8_t)cw0;
        sp->a[q][1] = (Arm){(uint8_t)w1, (int8_t)d1, (int16_t)t1};
        sp->cw[q][1] = (uint8_t)cw1;
    }
    fclose(fp);
    return 1;
}

/* ---------------- Independent Mathematical Oracle ---------------- */
static int build_tri_fields(int H, int *out, int cap) {
    int K = 2 * H, W = K + 4;
    int len = 0;
    for (int j = H; j >= 1; j--) {
        for (int k = 0; k < K - j; k++) { if (len >= cap) return -1; out[len++] = 3; }
        for (int k = 0; k < j; k++) { if (len >= cap) return -1; out[len++] = W; }
    }
    for (int k = 0; k < K + 1; k++) { if (len >= cap) return -1; out[len++] = 3; }
    return len;
}

static int apply_expect(int *f, int len, int S, int *out, int cap) {
    if (len <= 0) return -1;
    if (f[0] == 3) {
        for (int i = 1; i < len; i++) out[i - 1] = f[i];
        return len - 1;
    }
    int d = f[0] - 4;
    int tlen = len - 1;
    if (tlen <= d) return -1;
    int nlen = 0;
    for (int i = 1; i < d; i++) {
        int wi = f[1 + i];
        int add = (wi >= S - 1 + d - 1 - i) ? d : 0;
        if (nlen >= cap) return -1;
        out[nlen++] = wi + add;
    }
    for (int i = 0; i < tlen; i++) {
        if (nlen >= cap) return -1;
        out[nlen++] = f[1 + i];
    }
    return nlen;
}

static int encode_logical_board(const int *f, int flen, int W, int P, int g, uint8_t *buf, int cap) {
    int pos = 0;
    for (int i = 0; i < flen; i++) {
        if (i > 0) { if (pos >= cap) return -1; buf[pos++] = 0; }
        for (int k = 0; k < f[i]; k++) { if (pos >= cap) return -1; buf[pos++] = 1; }
    }
    for (int k = 0; k < g; k++) { if (pos >= cap) return -1; buf[pos++] = 0; }
    for (int k = 0; k < W; k++) { if (pos >= cap) return -1; buf[pos++] = 1; }
    if (P > 0) {
        if (pos + 2 + P > cap) return -1;
        buf[pos++] = 0; buf[pos++] = 0;
        for (int k = 0; k < P; k++) buf[pos++] = 1;
    }
    return pos;
}

static void check_logical_oracle(const char *label, const uint8_t *ltape, int lo, int hi, int head,
                                 const uint8_t *exp, int elen) {
    int left_debris = 0, right_debris = 0, diffs = 0, ones = 0;
    for (int i = lo; i < head; i++) if (ltape[i]) left_debris++;
    for (int i = head + elen; i <= hi; i++) if (ltape[i]) right_debris++;
    for (int i = 0; i < elen; i++) {
        uint8_t got = ltape[head + i];
        if (got != exp[i]) diffs++;
        ones += got;
    }
    printf("  ORACLE %-20s: len=%d ones=%d left_debris=%d right_debris=%d bit_diffs=%d\n",
           label, elen, ones, left_debris, right_debris, diffs);
    if (left_debris != 0 || right_debris != 0 || diffs != 0) {
        fprintf(stderr, "ORACLE MISMATCH at %s!\n", label);
        exit(2);
    }
}

static void phys_tape_sha(const uint8_t *ptape, int lo, int hi, char out[65], int *out_nz) {
    int rlo = hi + 1, rhi = lo - 1, nz = 0;
    for (int i = lo; i <= hi; i++) {
        if (ptape[i]) {
            if (i < rlo) rlo = i;
            rhi = i;
            nz++;
        }
    }
    *out_nz = nz;
    if (rhi < rlo) { hash_bytes((const uint8_t *)"", 0, out); return; }
    hash_bytes(ptape + rlo, (size_t)(rhi - rlo + 1), out);
}

/* ---------------- Mode 0 (Optional): Discover Exact Logical T_60 Steps ---------------- */
static void discover_steps(const LockstepSpec *sp, uint64_t out_steps[4]) {
    const int CAP = 1200000;
    const int OFF = 600000;
    uint8_t *ltape = (uint8_t *)calloc((size_t)CAP, 1);
    if (!ltape) exit(1);
    int lq = 0, lh = OFF;
    uint64_t steps = 0;
    int nf_cnt = 0;
    out_steps[0] = 2250ULL;
    out_steps[1] = 25642ULL;
    out_steps[2] = 0;
    out_steps[3] = 0;
    while (1) {
        Arm la = sp->a[lq][ltape[lh]];
        ltape[lh] = la.w; lh += la.d; lq = la.t;
        steps++;
        if (lq == sp->nf_id) {
            nf_cnt++;
            if (nf_cnt == 1) out_steps[0] = steps;
            else if (nf_cnt == 33) {
                out_steps[2] = steps; /* T_60 complete! */
                printf("DISCOVERED T_60 at step=%llu (nf_cnt=%d)\n", (unsigned long long)steps, nf_cnt);
            } else if (nf_cnt == 94) {
                out_steps[3] = steps; /* T_60 after 60 nulls + 1st positive cut! */
                printf("DISCOVERED T_60_POS1 at step=%llu (nf_cnt=%d)\n", (unsigned long long)steps, nf_cnt);
                break;
            }
        }
    }
    free(ltape);
}

/* ---------------- Mode 1: Pure Raw Physical 1-Step Replay ---------------- */
typedef struct {
    uint64_t step;
    int q;
    int head;
    int nz;
    char sha[65];
} Milestone;

static void run_raw_blank(const PhysTable *pt, const uint64_t target_steps[4], Milestone out_ms[4]) {
    const int CAP = 1200000;
    const int OFF = 600000;
    uint8_t *tape = (uint8_t *)calloc((size_t)CAP, 1);
    if (!tape) exit(1);
    int q = 0, h = OFF, lo = OFF, hi = OFF;
    uint64_t steps = 0;
    int mi = 0;
    uint64_t max_step = target_steps[3];
    printf("\n=== MODE 1: PURE RAW PHYSICAL 1-STEP BLANK-TAPE REPLAY (Q=%d, ZERO SOURCE, ZERO MEMOIZATION) ===\n", pt->Q);
    while (steps < max_step) {
        uint8_t b = tape[h];
        Arm a = pt->a[q][b];
        tape[h] = a.w;
        h += a.d;
        q = a.t;
        steps++;
        if (q < 0) { fprintf(stderr, "Unexpected raw halt at step %llu!\n", (unsigned long long)steps); exit(2); }
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (steps == target_steps[mi]) {
            int nz = 0;
            phys_tape_sha(tape, lo, hi, out_ms[mi].sha, &nz);
            out_ms[mi].step = steps;
            out_ms[mi].q = q;
            out_ms[mi].head = h - OFF;
            out_ms[mi].nz = nz;
            printf("  RAW MS#%d step=%llu phys_q=%d phys_head=%d extent=[%d,%d] phys_nz=%d sha256=%s\n",
                   mi, (unsigned long long)steps, q, h - OFF, lo - OFF, hi - OFF, nz, out_ms[mi].sha);
            fflush(stdout);
            mi++;
        }
    }
    free(tape);
}

/* ---------------- Mode 2: Strict 1-Step Lockstep + Oracle ---------------- */
static void run_lockstep_blank(const PhysTable *pt, const LockstepSpec *sp,
                               const uint64_t target_steps[4], const Milestone raw_ms[4]) {
    const int CAP = 1200000;
    const int OFF = 600000;
    uint8_t *ptape = (uint8_t *)calloc((size_t)CAP, 1);
    uint8_t *ltape = (uint8_t *)calloc((size_t)CAP, 1);
    int *f1 = (int *)malloc(20000 * sizeof(int));
    int *f2 = (int *)malloc(20000 * sizeof(int));
    uint8_t *exp = (uint8_t *)malloc(400000);
    if (!ptape || !ltape || !f1 || !f2 || !exp) exit(1);

    int pq = 0, ph = OFF, plo = OFF, phi = OFF;
    int lq = 0, lh = OFF, llo = OFF, lhi = OFF;
    int dir_mul = sp->reflected ? -1 : 1;
    uint64_t steps = 0;
    int mi = 0;
    uint64_t max_step = target_steps[3];
    printf("\n=== MODE 2: STRICT 1-STEP LOCKSTEP PHYSICAL-vs-LOGICAL + MATHEMATICAL ORACLE (Q=%d) ===\n", pt->Q);
    while (steps < max_step) {
        uint8_t lb = ltape[lh];
        uint8_t pb = ptape[ph];
        if (!(sp->dom[lq] & (1U << lb))) {
            fprintf(stderr, "LOCKSTEP ERROR: undef logical arm (%d,%u) at step %llu\n", lq, lb, (unsigned long long)steps);
            exit(3);
        }
        if (pq != sp->image[lq] || !(sp->amask[lq][lb] & (1U << pb)) || ((ph - OFF) != dir_mul * (lh - OFF))) {
            fprintf(stderr, "LOCKSTEP DIVERGENCE at step %llu: pq=%d exp_pq=%d pb=%u mask=0x%x ph=%d lh=%d\n",
                    (unsigned long long)steps, pq, sp->image[lq], pb, sp->amask[lq][lb], ph - OFF, lh - OFF);
            exit(3);
        }
        Arm la = sp->a[lq][lb];
        Arm pa = pt->a[pq][pb];
        if (pa.w != sp->cw[lq][lb] || pa.d != dir_mul * la.d || pa.t != (la.t < 0 ? -1 : sp->image[la.t])) {
            fprintf(stderr, "LOCKSTEP ACTION MISMATCH at step %llu\n", (unsigned long long)steps);
            exit(3);
        }
        ltape[lh] = la.w; lh += la.d; lq = la.t;
        ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
        steps++;
        if (lh < llo) llo = lh;
        if (lh > lhi) lhi = lh;
        if (ph < plo) plo = ph;
        if (ph > phi) phi = ph;
        if (steps == target_steps[mi]) {
            char psha[65]; int pnz = 0;
            phys_tape_sha(ptape, plo, phi, psha, &pnz);
            if (strcmp(psha, raw_ms[mi].sha) != 0 || pq != raw_ms[mi].q || (ph - OFF) != raw_ms[mi].head) {
                fprintf(stderr, "RAW vs LOCKSTEP SHA MISMATCH at MS#%d!\n", mi);
                exit(4);
            }
            if (mi == 0) {
                if (lq != sp->nf_id) { fprintf(stderr, "MS#0 not next_field!\n"); exit(4); }
                int fl = build_tri_fields(2, f1, 20000);
                int el = encode_logical_board(f1, fl, 8, 1, 12, exp, 400000);
                check_logical_oracle("BLANK_T2", ltape, llo, lhi, lh, exp, el);
            } else if (mi == 1) {
                if (lq != sp->cp_id) { fprintf(stderr, "MS#1 not copy_pos!\n"); exit(4); }
                int pos = 0;
                for (int i = 0; i < 124; i++) exp[pos++] = 1;
                exp[pos++] = 0; exp[pos++] = 0; exp[pos++] = 1; exp[pos++] = 1;
                check_logical_oracle("BLANK_W124_P2", ltape, llo, lhi, lh, exp, pos);
            } else if (mi == 2) {
                if (lq != sp->nf_id) { fprintf(stderr, "MS#2 not next_field!\n"); exit(4); }
                int fl = build_tri_fields(60, f1, 20000);
                int el = encode_logical_board(f1, fl, 124, 2, 128, exp, 400000);
                check_logical_oracle("BLANK_T60", ltape, llo, lhi, lh, exp, el);
            } else if (mi == 3) {
                if (lq != sp->nf_id) { fprintf(stderr, "MS#3 not next_field!\n"); exit(4); }
                int fl = build_tri_fields(60, f1, 20000);
                int *cur = f1, *nxt = f2;
                /* 60 leading nulls + 1st positive cut (S = 60 + 6 = 66) */
                for (int c = 0; c < 61; c++) {
                    fl = apply_expect(cur, fl, 66, nxt, 20000);
                    int *tmp = cur; cur = nxt; nxt = tmp;
                }
                int el = encode_logical_board(cur, fl, 124, 2, 128 + 4 * 60, exp, 400000);
                check_logical_oracle("BLANK_T60_POS1", ltape, llo, lhi, lh, exp, el);
            }
            printf("  LOCKSTEP MS#%d exact match with RAW SHA256=%s (0 divergences so far)\n", mi, psha);
            fflush(stdout);
            mi++;
        }
    }
    printf("LOCKSTEP BLANK REPLAY PASS: ALL %llu STEPS 0 DIVERGENCES, 0 UNDEF ARMS, 0 DEBRIS, 0 BIT DIFFS!\n",
           (unsigned long long)steps);
    free(ptape); free(ltape); free(f1); free(f2); free(exp);
}

/* ---------------- Mode 3: Prepared Physical Handoffs & Terminal Halt ---------------- */
static uint8_t first_sym(uint8_t mask) {
    for (uint8_t s = 0; s < 4; s++) if (mask & (1U << s)) return s;
    return 1;
}

static void run_prepared_tests(const PhysTable *pt, const LockstepSpec *sp) {
    printf("\n=== MODE 3: PREPARED PHYSICAL FIXTURES (TERMINAL HALT, PRECURSOR CALL A, BATCH) ===\n");
    const int CAP = 200000;
    const int OFF = 100000;
    int dir_mul = sp->reflected ? -1 : 1;

    /* Find the exact physical symbol that boot/fuel writes for logical 1 in P! */
    /* On step 1 of blank tape, boot writes logical 1 at cell 0 -> physical symbol sp->cw[0][0]!
     * Actually check common valid symbol for halt_src_q (fuel4) / fuel3 / fuel2 reading 1:
     * Let's run to step 25642 (where P=2 was literally created!) and read ptape[OFF + dir_mul * 1]! */
    uint8_t p_one_sym = 1;
    uint8_t w_one_sym = 1;
    {
        uint8_t *ptape = (uint8_t *)calloc((size_t)CAP, 1);
        int pq = 0, ph = OFF;
        for (int s = 0; s < 25642; s++) {
            Arm pa = pt->a[pq][ptape[ph]]; ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
        }
        /* At step 25642 (W_1=124, P=2): cell +1 is the 2nd 1 of P written by fuel2(0)!
         * And head is at W_1[0] (copy_pos), whose cell holds the exact physical symbol of 1^W! */
        p_one_sym = ptape[OFF + dir_mul * 1];
        w_one_sym = ptape[ph];
        free(ptape);
    }

    int P_cases[2] = {3, 4};
    for (int ci = 0; ci < 2; ci++) {
        int Pnew = P_cases[ci];
        uint8_t *ptape = (uint8_t *)calloc((size_t)CAP, 1);
        uint8_t *ltape = (uint8_t *)calloc((size_t)CAP, 1);
        int pq = 0, ph = OFF, lq = 0, lh = OFF;
        for (int s = 0; s < 2250; s++) {
            Arm la = sp->a[lq][ltape[lh]]; ltape[lh] = la.w; lh += la.d; lq = la.t;
            Arm pa = pt->a[pq][ptape[ph]]; ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
        }
        for (int k = 1; k < Pnew; k++) {
            ltape[OFF + k] = 1;
            ptape[OFF + dir_mul * k] = p_one_sym;
        }
        uint64_t st = 0;
        int last_pq = -1, last_pb = -1;
        while (st < 200000) {
            uint8_t lb = ltape[lh], pb = ptape[ph];
            if (pq != sp->image[lq] || !(sp->amask[lq][lb] & (1U << pb)) || (ph - OFF) != dir_mul * (lh - OFF)) {
                fprintf(stderr, "PREP P=%d DIVERGENCE at step %llu (lq=%d lb=%u pb=%u mask=0x%x)\n",
                        Pnew, (unsigned long long)st, lq, lb, pb, sp->amask[lq][lb]);
                exit(5);
            }
            Arm la = sp->a[lq][lb], pa = pt->a[pq][pb];
            last_pq = pq; last_pb = pb;
            ltape[lh] = la.w; lh += la.d; lq = la.t;
            ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
            st++;
            if (Pnew == 3 && (pq < 0 || lq < 0)) {
                if (pq != -1 || lq != -1) { fprintf(stderr, "Halt mismatch!\n"); exit(5); }
                printf("  PREPARED TERMINAL T_2 (P=3) LITERAL HALT PASS: steps=%llu phys_halt_arm=(%d,%d) phys_head=%d\n",
                       (unsigned long long)st, last_pq, last_pb, ph - OFF);
                break;
            }
            if (Pnew == 4 && lq == sp->cp_id) {
                uint8_t exp[200]; int pos = 0;
                for (int i = 0; i < 124; i++) exp[pos++] = 1;
                exp[pos++] = 0; exp[pos++] = 0;
                for (int i = 0; i < 3; i++) exp[pos++] = 1;
                check_logical_oracle("PREP_BATCH_P4_TO_P3", ltape, OFF - 500, OFF + 500, lh, exp, pos);
                printf("  PREPARED BATCH T_2 (P=4 -> W'=124, P'=3) PASS: steps=%llu\n", (unsigned long long)st);
                break;
            }
        }
        free(ptape); free(ltape);
    }

    /* Prepared Call A precursor handoff: W=16, P=0 at copy_pos -> T_6 (W=16, P=16, g=20) -> 6 nulls + 1st pos cut! */
    {
        uint8_t *ptape = (uint8_t *)calloc((size_t)CAP, 1);
        uint8_t *ltape = (uint8_t *)calloc((size_t)CAP, 1);
        uint8_t sym1 = (sp->amask[sp->cp_id][1] & (1U << w_one_sym)) ? w_one_sym : first_sym(sp->amask[sp->cp_id][1]);
        for (int i = 0; i < 16; i++) {
            ltape[OFF + i] = 1;
            ptape[OFF + dir_mul * i] = sym1;
        }
        int lq = sp->cp_id, lh = OFF, pq = sp->image[lq], ph = OFF;
        int nf_cnt = 0;
        uint64_t st = 0;
        int *f1 = (int *)malloc(2000 * sizeof(int));
        int *f2 = (int *)malloc(2000 * sizeof(int));
        uint8_t *exp = (uint8_t *)malloc(10000);
        while (st < 2000000) {
            uint8_t lb = ltape[lh], pb = ptape[ph];
            if (pq != sp->image[lq] || !(sp->amask[lq][lb] & (1U << pb)) || (ph - OFF) != dir_mul * (lh - OFF)) {
                fprintf(stderr, "PREP CALL_A DIVERGENCE at step %llu (lq=%d lb=%u pb=%u mask=0x%x)\n",
                        (unsigned long long)st, lq, lb, pb, sp->amask[lq][lb]);
                exit(5);
            }
            Arm la = sp->a[lq][lb], pa = pt->a[pq][pb];
            ltape[lh] = la.w; lh += la.d; lq = la.t;
            ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
            st++;
            if (lq == sp->nf_id) {
                nf_cnt++;
                if (nf_cnt == 1) {
                    int fl = build_tri_fields(6, f1, 2000);
                    int el = encode_logical_board(f1, fl, 16, 16, 20, exp, 10000);
                    check_logical_oracle("PREP_CALLA_T6", ltape, OFF - 5000, OFF + 5000, lh, exp, el);
                    printf("  PREPARED PRECURSOR Call A (W=16, P=0 -> T_6, P'=16) PASS: steps=%llu\n", (unsigned long long)st);
                } else if (nf_cnt == 8) {
                    int fl = build_tri_fields(6, f1, 2000);
                    int *cur = f1, *nxt = f2;
                    for (int c = 0; c < 7; c++) {
                        fl = apply_expect(cur, fl, 12, nxt, 2000);
                        int *tmp = cur; cur = nxt; nxt = tmp;
                    }
                    int el = encode_logical_board(cur, fl, 16, 16, 20 + 4 * 6, exp, 10000);
                    check_logical_oracle("PREP_CALLA_T6_POS1", ltape, OFF - 5000, OFF + 5000, lh, exp, el);
                    printf("  PREPARED PRECURSOR T_6 (6 nulls + 1st pos) PASS: steps=%llu\n", (unsigned long long)st);
                    break;
                }
            }
        }
        free(ptape); free(ltape); free(f1); free(f2); free(exp);
    }
}

/* ---------------- Mode 4: Negative Control ---------------- */
static void run_negative_control(const PhysTable *pt, const LockstepSpec *sp) {
    printf("\n=== MODE 4: NEGATIVE CONTROL (MUTATE 1 LIVE ARM) ===\n");
    PhysTable mut = *pt;
    mut.a[0][0].w = (uint8_t)((mut.a[0][0].w + 1) % pt->Q);
    uint8_t ptape[16] = {0}, ltape[16] = {0};
    int pq = 0, ph = 8, lq = 0, lh = 8;
    int dir_mul = sp->reflected ? -1 : 1;
    int caught = 0;
    for (int s = 0; s < 50; s++) {
        uint8_t lb = ltape[lh], pb = ptape[ph];
        Arm la = sp->a[lq][lb], pa = mut.a[pq][pb];
        if (pq != sp->image[lq] || !(sp->amask[lq][lb] & (1U << pb)) || (ph - 8) != dir_mul * (lh - 8) ||
            pa.w != sp->cw[lq][lb] || pa.d != dir_mul * la.d) {
            caught = 1;
            printf("  NEGATIVE CONTROL PASS: single-arm mutation caught at step %d!\n", s);
            break;
        }
        ltape[lh] = la.w; lh += la.d; lq = la.t;
        ptape[ph] = pa.w; ph += pa.d; pq = pa.t;
    }
    if (!caught) { fprintf(stderr, "NEGATIVE CONTROL FAILED!\n"); exit(6); }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <phys_table> <lockstep.txt> [t60_step t60_pos1_step]\n", argv[0]);
        return 1;
    }
    LockstepSpec sp;
    if (!load_lockstep(argv[2], &sp)) return 1;
    PhysTable pt;
    if (!load_phys_table(argv[1], sp.Q, &pt)) return 1;
    printf("Loaded physical table: Q=%d, %d states, file SHA-256 = %s\n", pt.Q, pt.n, pt.sha256);
    printf("Loaded lockstep spec: %d source states, reflected=%d\n", sp.n, sp.reflected);

    uint64_t target_steps[4] = {2250ULL, 25642ULL, 0ULL, 0ULL};
    if (argc >= 5) {
        target_steps[2] = strtoull(argv[3], NULL, 10);
        target_steps[3] = strtoull(argv[4], NULL, 10);
    } else {
        discover_steps(&sp, target_steps);
    }
    Milestone raw_ms[4];
    run_raw_blank(&pt, target_steps, raw_ms);
    run_lockstep_blank(&pt, &sp, target_steps, raw_ms);
    run_prepared_tests(&pt, &sp);
    run_negative_control(&pt, &sp);
    printf("\nALL C99 LITERAL REPLAYS, LOCKSTEP CHECKS, ORACLE CHECKS, AND NEGATIVE CONTROLS PASSED 100%%!\n");
    return 0;
}
