/* Differential test for proof/hqc51/rs_split51.c: compute_error_locator_polynomial_split and
   reed_solomon_decode_split against the originals in the vendored reed_solomon.c (v5.1.0), on the
   same inputs. Build per parameter set with -I proof/hqc51 -I target/hqc-5.1/hqc-<p>
   -I target/hqc-5.1/code -I target/hqc-5.1/kem. Exits 1 on any difference.

   Locator inputs: syndromes of real codewords with 0 .. t + 3 byte errors, sparse random syndromes,
   and syndromes zero on a prefix or suffix. Decoder inputs: codewords with 0 .. t + 3 byte errors. */
#include "rs_split51.c"
#include <stdio.h>
#include <stdlib.h>

static unsigned long long s = 88172645463325252ULL;
static unsigned r(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (unsigned)s; }

static void noisy_codeword(uint64_t *cdww, int w) {
    uint64_t msgw[8] = {0};
    uint8_t *msg = (uint8_t *)msgw, *cdw = (uint8_t *)cdww;
    for (int i = 0; i < PARAM_K; i++) msg[i] = r();
    reed_solomon_encode(cdww, msgw);
    for (int k = 0; k < w; k++) cdw[r() % PARAM_N1] ^= (r() % 255) + 1;
}

int main(void) {
    int bad = 0, n_bm = 0, n_dec = 0;
    for (int t = 0; t < 2000; t++, n_bm++) {
        uint16_t syn[2 * PARAM_T] = {0}, a[PARAM_T + 1] = {0}, b[PARAM_T + 1] = {0};
        int kind = t % 4;
        if (kind < 2) {
            uint64_t cdww[16] = {0};
            noisy_codeword(cdww, (t / 4) % (PARAM_T + 4));
            compute_syndromes(syn, (uint8_t *)cdww);
        } else if (kind == 2) {
            for (int i = 0; i < 2 * PARAM_T; i++) syn[i] = (r() & 1) ? 0 : (r() & 0xff);
        } else {
            int z = r() % (2 * PARAM_T), pre = r() & 1;
            for (int i = 0; i < 2 * PARAM_T; i++) syn[i] = ((pre ? i < z : i >= z) ? 0 : (r() & 0xff));
        }
        compute_error_locator_polynomial(a, syn);
        compute_error_locator_polynomial_split(b, syn);
        if (memcmp(a, b, sizeof a)) bad++;
    }
    for (int t = 0; t < 2000; t++, n_dec++) {
        uint64_t cdww[16] = {0}, a[8] = {0}, b[8] = {0};
        noisy_codeword(cdww, t % (PARAM_T + 4));
        reed_solomon_decode(a, cdww);
        reed_solomon_decode_split(b, cdww);
        if (memcmp(a, b, sizeof a)) bad++;
    }
    printf("rs_split51_test: compute_error_locator_polynomial %d cases, reed_solomon_decode %d cases, %d differ\n", n_bm, n_dec, bad);
    return bad ? 1 : 0;
}
