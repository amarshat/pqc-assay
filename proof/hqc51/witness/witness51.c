/* Witnesses from the reference C (not a proof): run the vendored HQC v5.1.0 key generation and
   encryption with the real SHAKE256 (upstream symmetric.c and fips202.c, vendored byte for byte),
   recover the six sampled vectors by repeating the C's own sampler calls, and evaluate on each actual
   ciphertext the two hypotheses of Theorem 1 / Goal51_Close.rt51_goal_hqc<p>:

     (i)  x, y, h, r1, r2, e have no bits at or above n;
     (ii) the vendored reed_muller_decode, run on the word w = v xor Truncate(u y) that decryption
          decodes, returns at most t bytes different from the Reed-Solomon codeword of m.

   It also evaluates the discarded radius condition (at most t blocks whose noise w xor RM(cs) has
   weight >= 32 mu), checks that hqc_pke_decrypt returns m, and prints the distribution of wrongly
   decoded blocks. Seeds, theta and m come from SHAKE256 of "witness51", the parameter set and the run
   index, so every run is reproducible. Build and run: run_witness.sh. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "code.h"
#include "gf2x.h"
#include "hqc.h"
#include "parameters.h"
#include "reed_muller.h"
#include "reed_solomon.h"
#include "symmetric.h"
#include "vector.h"

#define MU (PARAM_N2 / 128)
#ifndef VEC_K_SIZE_64
#define VEC_K_SIZE_64 CEIL_DIVIDE(PARAM_K, 8)
#endif
#define BLOCK_WORDS (PARAM_N2 / 64)
#define T51 ((PARAM_G - 1) / 2)  /* t: the generator has degree 2t */

static int hi_zero(const uint64_t *v) {
    for (int i = PARAM_N; i < 64 * VEC_N_SIZE_64; i++)
        if ((v[i / 64] >> (i % 64)) & 1) return 0;
    return 1;
}

static int popcount_words(const uint64_t *v, int n) {
    int c = 0;
    for (int i = 0; i < n; i++) c += __builtin_popcountll(v[i]);
    return c;
}

int main(int argc, char **argv) {
    long runs = argc > 1 ? atol(argv[1]) : 1000;
    long ok_i = 0, ok_ii = 0, ok_radius = 0, ok_dec = 0, hist[PARAM_N1 + 1] = {0};
    int max_wrong = 0, max_heavy = 0;
    for (long run = 0; run < runs; run++) {
        uint8_t tag[24] = "witness51";
        tag[10] = (uint8_t)PARAM_N1;
        memcpy(tag + 12, &run, sizeof run);
        shake256_xof_ctx g;
        xof_init(&g, tag, sizeof tag);
        uint8_t seed[SEED_BYTES], theta[SEED_BYTES];
        uint64_t m[VEC_K_SIZE_64] = {0};
        xof_get_bytes(&g, seed, SEED_BYTES);
        xof_get_bytes(&g, theta, SEED_BYTES);
        xof_get_bytes(&g, (uint8_t *)m, VEC_K_SIZE_BYTES);

        uint8_t ek[PUBLIC_KEY_BYTES_PKE] = {0}, dk[SEED_BYTES] = {0};
        uint64_t u[VEC_N_SIZE_64] = {0}, v[VEC_N1N2_SIZE_64] = {0};
        hqc_pke_keygen(ek, dk, seed);
        hqc_pke_encrypt(u, v, ek, m, theta);

        /* the six vectors, sampled as hqc_pke_keygen and hqc_pke_encrypt sample them */
        uint8_t ks[2 * SEED_BYTES];
        uint64_t x[VEC_N_SIZE_64] = {0}, y[VEC_N_SIZE_64] = {0}, h[VEC_N_SIZE_64] = {0};
        uint64_t r1[VEC_N_SIZE_64] = {0}, r2[VEC_N_SIZE_64] = {0}, e[VEC_N_SIZE_64] = {0};
        shake256_xof_ctx c;
        hash_i(ks, seed);
        xof_init(&c, ks, SEED_BYTES);
        vect_sample_fixed_weight1(&c, y, PARAM_OMEGA);
        vect_sample_fixed_weight1(&c, x, PARAM_OMEGA);
        xof_init(&c, ks + SEED_BYTES, SEED_BYTES);
        vect_set_random(&c, h);
        xof_init(&c, theta, SEED_BYTES);
        vect_sample_fixed_weight2(&c, r2, PARAM_OMEGA_R);
        vect_sample_fixed_weight2(&c, e, PARAM_OMEGA_E);
        vect_sample_fixed_weight2(&c, r1, PARAM_OMEGA_R);
        int hyp_i = hi_zero(x) && hi_zero(y) && hi_zero(h) && hi_zero(r1) && hi_zero(r2) && hi_zero(e);

        /* consistency: the recovered vectors give the same ciphertext */
        uint64_t s[VEC_N_SIZE_64] = {0}, t1[VEC_N_SIZE_64] = {0}, uu[VEC_N_SIZE_64] = {0};
        vect_mul(s, y, h);
        vect_add(s, x, s, VEC_N_SIZE_64);
        vect_mul(uu, r2, h);
        vect_add(uu, r1, uu, VEC_N_SIZE_64);
        if (memcmp(uu, u, sizeof u) || memcmp(s, ek + SEED_BYTES, VEC_N_SIZE_BYTES)) {
            fprintf(stderr, "run %ld: recovered vectors do not reproduce u or s\n", run);
            return 2;
        }

        /* (ii): w = v xor Truncate(u y), decoded by the vendored Reed-Muller decoder */
        uint64_t w[VEC_N_SIZE_64] = {0};
        vect_mul(t1, y, u);
        vect_truncate(t1);
        vect_add(w, v, t1, VEC_N1N2_SIZE_64);
        uint64_t rm[VEC_N1_SIZE_64] = {0}, cs[VEC_N1_SIZE_64] = {0}, enc[VEC_N1N2_SIZE_64] = {0};
        reed_muller_decode(rm, w);
        reed_solomon_encode(cs, m);
        int wrong = 0;
        for (int i = 0; i < PARAM_N1; i++) wrong += ((uint8_t *)rm)[i] != ((uint8_t *)cs)[i];
        hist[wrong]++;
        if (wrong > max_wrong) max_wrong = wrong;
        int hyp_ii = wrong <= T51;

        /* the discarded radius condition: blocks with noise weight >= 32 mu */
        reed_muller_encode(enc, cs);
        int heavy = 0;
        for (int b = 0; b < PARAM_N1; b++) {
            uint64_t nz[BLOCK_WORDS];
            for (int j = 0; j < BLOCK_WORDS; j++) nz[j] = w[b * BLOCK_WORDS + j] ^ enc[b * BLOCK_WORDS + j];
            heavy += popcount_words(nz, BLOCK_WORDS) >= 32 * MU;
        }
        if (heavy > max_heavy) max_heavy = heavy;

        uint64_t mo[VEC_K_SIZE_64] = {0};
        hqc_pke_decrypt(mo, dk, u, v);
        ok_dec += !memcmp(mo, m, VEC_K_SIZE_BYTES);
        ok_i += hyp_i;
        ok_ii += hyp_ii;
        ok_radius += heavy <= T51;

        if (run == 0) {
            printf("witness run 0: seed=");
            for (int i = 0; i < SEED_BYTES; i++) printf("%02x", seed[i]);
            printf(" theta=");
            for (int i = 0; i < SEED_BYTES; i++) printf("%02x", theta[i]);
            printf(" m=");
            for (int i = 0; i < VEC_K_SIZE_BYTES; i++) printf("%02x", ((uint8_t *)m)[i]);
            printf("\n  (i) %s, wrong RM bytes %d (t = %d), heavy blocks %d, decrypt %s\n", hyp_i ? "holds" : "FAILS",
                   wrong, T51, heavy, memcmp(mo, m, VEC_K_SIZE_BYTES) ? "WRONG" : "returns m");
        }
    }
    printf("n=%d t=%d runs=%ld: (i) held %ld, (ii) held %ld, radius condition held %ld, decrypt returned m %ld\n",
           PARAM_N, T51, runs, ok_i, ok_ii, ok_radius, ok_dec);
    printf("max wrong RM bytes %d, max heavy blocks %d; wrong-byte histogram:", max_wrong, max_heavy);
    for (int i = 0; i <= max_wrong; i++) printf(" %d:%ld", i, hist[i]);
    printf("\n");
    return (ok_i == runs && ok_ii == runs && ok_dec == runs) ? 0 : 1;
}
