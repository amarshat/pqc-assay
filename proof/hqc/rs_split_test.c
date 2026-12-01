/* Differential test for proof/hqc/rs_split.c: compute_elp_split, compute_error_values_split and
   reed_solomon_decode_split against the originals in reed_solomon.c, on the same inputs. Build per parameter set with
   -I target/hqc/hqc-<p> -I target/hqc (make hqc-rsdec). Exits 1 on any difference.

   compute_elp inputs: syndromes of real codewords carrying 0 .. delta + 3 byte errors (so the
   degree logic sees d = 0, ties and failures), sparse random syndromes, and syndromes that are zero
   on a prefix or a suffix. compute_error_values inputs: random z, and error vectors with 1/8 to 8/8
   of positions nonzero (fewer and more than delta nonzero entries). reed_solomon_decode inputs:
   codewords with 0 .. delta + 3 byte errors. */
#include "rs_split.c"
#include <stdio.h>
#include <stdlib.h>

static unsigned long long s = 88172645463325252ULL;
static unsigned r(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (unsigned)s; }

int main(void) {
    int bad = 0, n_elp = 0, n_ev = 0, n_dec = 0;

    for (int t = 0; t < 2000; t++, n_elp++) {
        uint16_t syn[2 * PARAM_DELTA] = {0};
        uint16_t a[1 << PARAM_FFT] = {0}, b[1 << PARAM_FFT] = {0};
        int kind = t % 4;
        if (kind < 2) {
            uint64_t msgw[8] = {0}, cdww[16] = {0};
            uint8_t *msg = (uint8_t *)msgw, *cdw = (uint8_t *)cdww;
            for (int i = 0; i < PARAM_K; i++) msg[i] = r();
            reed_solomon_encode(cdww, msgw);
            int w = (t / 4) % (PARAM_DELTA + 4);
            for (int k = 0; k < w; k++) cdw[r() % PARAM_N1] ^= (r() % 255) + 1;
            compute_syndromes(syn, cdw);
        } else if (kind == 2) {
            for (int i = 0; i < 2 * PARAM_DELTA; i++) syn[i] = (r() & 1) ? 0 : (r() & 0xff);
        } else {
            int z = r() % (2 * PARAM_DELTA), pre = r() & 1;
            for (int i = 0; i < 2 * PARAM_DELTA; i++) syn[i] = ((pre ? i < z : i >= z) ? 0 : (r() & 0xff));
        }
        uint16_t da = compute_elp(a, syn), db = compute_elp_split(b, syn);
        if (da != db || memcmp(a, b, sizeof a)) bad++;
    }

    for (int t = 0; t < 2000; t++, n_ev++) {
        uint16_t z[PARAM_N1], a[PARAM_N1], b[PARAM_N1];
        uint8_t err[1 << PARAM_M] = {0};
        for (int i = 0; i < PARAM_N1; i++) { z[i] = r() & ((t & 1) ? 0xff : 0xffff); a[i] = b[i] = r(); }
        int dens = 1 + t % 8;
        for (int i = 0; i < PARAM_N1; i++) err[i] = (r() % 8 < (unsigned)dens) ? (r() & 0xff) : 0;
        compute_error_values(a, z, err);
        compute_error_values_split(b, z, err);
        if (memcmp(a, b, sizeof a)) bad++;
    }

    for (int t = 0; t < 2000; t++, n_dec++) {
        uint64_t msgw[8] = {0}, cdww[16] = {0}, a[8] = {0}, b[8] = {0};
        uint8_t *msg = (uint8_t *)msgw, *cdw = (uint8_t *)cdww;
        for (int i = 0; i < PARAM_K; i++) msg[i] = r();
        reed_solomon_encode(cdww, msgw);
        int w = t % (PARAM_DELTA + 4);
        for (int k = 0; k < w; k++) cdw[r() % PARAM_N1] ^= (r() % 255) + 1;
        reed_solomon_decode(a, cdww);
        reed_solomon_decode_split(b, cdww);
        if (memcmp(a, b, sizeof a)) bad++;
    }

    printf("rs_split_test: compute_elp %d cases, compute_error_values %d cases, reed_solomon_decode %d cases, %d differ\n", n_elp, n_ev, n_dec, bad);
    return bad ? 1 : 0;
}
