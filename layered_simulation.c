
/* layered_simulation.c - event-by-event simulation of the lambda-mixed Moran process on a layered weighted graph:
   layer i has n[i] vertices; consecutive layers are completely joined; pu[i] = share of a layer-i vertex's edge weight that goes to layer i+1
   (so weights that grow by a huge factor per layer never have to be stored).
   By symmetry the numbers k[i] of mutants per layer are a Markov chain. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct{uint64_t s[4];}rng;
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(rng*g){uint64_t*s=g->s;uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17; s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double U(rng*g){return (nx(g)>>11)*0x1.0p-53;}
static inline uint32_t R(rng*g,uint32_t n){return (uint32_t)(((nx(g)>>32)*(uint64_t)n)>>32);}
static void sd(rng*g,uint64_t z){for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t x=z;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;g->s[i]=x^(x>>31);}}
/* one run; returns 1 fixed, 0 extinct, 2 capped. rec: if nrec>0 stores k[] every recstep steps */
int run(int L,const int*n,const double*pu,const int*k0,double lam,double r,int64_t cap,uint64_t seed,int64_t*steps,int nrec,int64_t recstep,int*rec,int*nused){
  rng g; sd(&g,seed); int N=0; for(int i=0;i<L;i++)N+=n[i];
  int*st=malloc(L*sizeof(int)),*k=malloc(L*sizeof(int)); uint16_t*lay=malloc(N*sizeof(uint16_t));
  int a=0,m=0; for(int i=0;i<L;i++){st[i]=a; for(int j=0;j<n[i];j++)lay[a+j]=i; a+=n[i]; k[i]=k0[i]; m+=k0[i];}
  int64_t t=0; int q=0; double ir=1.0/r;
  while(m>0&&m<N&&t<cap){
    if(nrec&&t%recstep==0&&q<nrec){memcpy(rec+q*L,k,L*sizeof(int));q++;}
    t++;
    if(U(&g)<lam){ int v,i,mu; do{v=R(&g,N);i=lay[v];mu=(v-st[i])<k[i];}while(!mu&&U(&g)>ir);
      int j=U(&g)<pu[i]?i+1:i-1; int tm=(int)R(&g,n[j])<k[j];
      if(mu&&!tm){k[j]++;m++;} else if(!mu&&tm){k[j]--;m--;} }
    else { int v=R(&g,N),i=lay[v]; int tm=(v-st[i])<k[i]; double x=0; if(i<L-1)x+=pu[i]*k[i+1]/n[i+1]; if(i>0)x+=(1-pu[i])*k[i-1]/n[i-1];
      double pm=r*x/(1+(r-1)*x); int mu=U(&g)<pm;
      if(mu&&!tm){k[i]++;m++;} else if(!mu&&tm){k[i]--;m--;} }
  }
  if(nrec&&q<nrec){memcpy(rec+q*L,k,L*sizeof(int));q++;} if(nused)*nused=q;
  *steps=t; free(st);free(k);free(lay); return m==N?1:(m==0?0:2);
}
