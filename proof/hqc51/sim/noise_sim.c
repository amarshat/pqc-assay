/* Monte Carlo of HQC v5.1.0 decryption noise, NOT part of any proof. Written on 2026-12-06 to test the
   main theorem's hypothesis at the real parameters; it re-implements the Reed-Muller block decoder of target/hqc-5.1/code/reed_muller.c and
   samples x, y (weight omega) and r1, r2, e (weight omega_r) uniformly, not with the C samplers.
   Usage: cc -O2 -o noise_sim noise_sim.c && ./noise_sim <1|3|5> <trials> <seed>
   It prints the noise density, mean block weight, the per-block decoding-error rate, and how many
   ciphertexts meet the block-error hypothesis of the main theorem (at most t blocks decode wrongly)
   versus the unique-decoding condition (at most t blocks of weight >= 32 mu). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t s[2];
static uint64_t rnd(void){ uint64_t s1=s[0]; const uint64_t s0=s[1]; s[0]=s0; s1^=s1<<23; s[1]=s1^s0^(s1>>17)^(s0>>26); return s[1]+s0; }
static uint32_t rmod(uint32_t n){ return (uint32_t)(rnd() % n); }
static void sample(int n, int w, int *out){ for(int i=0;i<w;i++){ int ok; do{ out[i]=rmod(n); ok=1; for(int j=0;j<i;j++) if(out[j]==out[i]) ok=0; }while(!ok);} }
#define BIT0MASK(x) (int32_t)(-((x) & 1))
typedef union { uint32_t u32[4]; } cw_t;
static void encode(cw_t *word, int32_t message){
    int32_t f = BIT0MASK(message >> 7);
    f ^= BIT0MASK(message >> 0) & 0x55555555; f ^= BIT0MASK(message >> 1) & 0x33333333;
    f ^= BIT0MASK(message >> 2) & 0x0f0f0f0f; f ^= BIT0MASK(message >> 3) & 0xff00ff00;
    f ^= BIT0MASK(message >> 4) & 0xffff0000; word->u32[0]=f; f ^= BIT0MASK(message >> 5); word->u32[1]=f;
    f ^= BIT0MASK(message >> 6); word->u32[3]=f; f ^= BIT0MASK(message >> 5); word->u32[2]=f; }
static int32_t decode_block(cw_t *src, int mult){
    int16_t a[128], b[128];
    for(int part=0;part<4;part++) for(int bit=0;bit<32;bit++) a[part*32+bit]=src[0].u32[part]>>(bit^7)&1;
    for(int c=1;c<mult;c++) for(int part=0;part<4;part++) for(int bit=0;bit<32;bit++) a[part*32+bit]+=src[c].u32[part]>>(bit^7)&1;
    int16_t *p1=a,*p2=b;
    for(int pass=0;pass<7;pass++){ for(int i=0;i<64;i++){ p2[i]=p1[2*i]+p1[2*i+1]; p2[i+64]=p1[2*i]-p1[2*i+1]; } int16_t *t=p1;p1=p2;p2=t; }
    p1[0]-=64*mult;
    int32_t pav=0,pv=0,pp=0;
    for(int i=0;i<128;i++){ int32_t t=p1[i]; int32_t pm=-(t>0); int32_t ab=(pm&t)|(~pm&-t);
      pv = ab>pav ? t : pv; pp = ab>pav ? i : pp; pav = ab>pav ? ab : pav; }
    pp |= 128*(pv>0); return pp; }
int main(int argc,char**argv){
    int p=atoi(argv[1]); long K=atol(argv[2]); s[0]=0x9E3779B97F4A7C15ULL^atol(argv[3]); s[1]=0xD1B54A32D192ED03ULL;
    int n,n1,mu,t,w,wr;
    if(p==1){n=17669;n1=46;mu=3;t=15;w=67;wr=76;} else if(p==3){n=35851;n1=56;mu=5;t=16;w=101;wr=114;} else {n=57637;n1=90;mu=5;t=29;w=132;wr=150;}
    uint8_t *N=malloc(n); int x[200],y[200],r1[200],r2[200],e[200];
    long hist[100]={0}; long toterr=0, heavyok=0, okcts=0; double dens=0, bw=0; long maxerr=0;
    for(long k=0;k<K;k++){
        sample(n,w,x); sample(n,w,y); sample(n,wr,r1); sample(n,wr,r2); sample(n,wr,e);
        memset(N,0,n);
        for(int i=0;i<w;i++) for(int j=0;j<wr;j++){ N[(x[i]+r2[j])%n]^=1; N[(r1[j]+y[i])%n]^=1; }
        for(int j=0;j<wr;j++) N[e[j]]^=1;
        long ones=0; for(int i=0;i<n;i++) ones+=N[i]; dens+=(double)ones/n;
        int errs=0, heavy=0;
        for(int i=0;i<n1;i++){
            int m=rmod(256); cw_t cw[5]; int wt=0;
            for(int c=0;c<mu;c++){ encode(&cw[c],m);
                for(int bi=0;bi<128;bi++){ int pos=i*128*mu+c*128+bi; if(N[pos]){ cw[c].u32[bi/32]^=(1u<<(bi%32)); wt++; } } }
            bw+=wt; if(wt>=32*mu) heavy++;
            if(decode_block(cw,mu)!=m) errs++; }
        hist[errs<99?errs:99]++; toterr+=errs; if(errs>maxerr)maxerr=errs; if(errs<=t) okcts++; if(heavy<=t) heavyok++;
    }
    printf("hqc-%d trials=%ld density=%.4f mean_block_wt=%.1f radius=%d\n",p,K,dens/K,bw/(K*n1),32*mu);
    printf("  block-error rate=%.3e max errs/ct=%ld (t=%d); cts with <=t errs: %ld/%ld; cts with <=t heavy blocks: %ld/%ld\n",
        (double)toterr/(K*n1),maxerr,t,okcts,K,heavyok,K);
    printf("  hist:"); for(int i=0;i<=maxerr;i++) printf(" %d:%ld",i,hist[i]); printf("\n");
}
