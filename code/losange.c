// Recherche des îles en losange de 13 cases (centre pair c, 12 murs premiers) dans la spirale d'Ulam.
// Côté j (0 droite, 1 haut, 2 gauche, 3 bas), anneau K, position t le long du côté :
//   valeur = (2K-1)^2 + (2j+1)K + t.  Cellule (anneau k+r, position t+s).
// Usage : ./losange KMIN KMAX  -> affiche chaque île trouvée (vérifiée ensuite par BFS ailleurs).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int mr(u64 n){ if(n<2)return 0; static const u64 P[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%P[i]==0)return n==P[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(P[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static const int RW[12]={0,0,1,1,-1,-1,2,2,-2,-2,3,-3}, SW[12]={3,-3,2,-2,2,-2,1,-1,1,-1,0,0};
static inline u64 base(i64 K,int j){return (u64)(2*K-1)*(u64)(2*K-1)+(u64)(2*j+1)*K;}
#define NP 12
static const int SP[NP]={11,13,17,19,23,29,31,37,41,43,47,53};
int main(int argc,char**argv){ i64 K0=atoll(argv[1]),K1=atoll(argv[2]);
  long long cand=0,mrt=0,found=0;
  static unsigned char bad[NP][64][64][4]; // bad[p][k%p][t%p][j]
  for(int a=0;a<NP;a++){int p=SP[a]; for(int k=0;k<p;k++)for(int t=0;t<p;t++)for(int j=0;j<4;j++){ int b=0; for(int w=0;w<12;w++){ i64 K=k+p*1000+RW[w]; u64 v=base(K,j)+(u64)(t+p*1000+SW[w]); if(v%p==0){b=1;break;} } bad[a][k][t][j]=b; }}
  // roue modulo 210 sur t pour chaque (k mod 210, j)
  for(i64 k=K0;k<=K1;k++){
    for(int j=0;j<4;j++){
      u64 B[12]; for(int w=0;w<12;w++) B[w]=base(k+RW[w],j)+(u64)(SW[w]+ (i64)0); // valeur = B[w] + t  (t peut être négatif)
      // résidus admissibles de t modulo 210
      int ok[210]; int no=0;
      for(int r=0;r<210;r++){ int g=1; // t ≡ r : t pris = r - 210*BIG pour rester cohérent modulo
        for(int w=0;w<12&&g;w++){ u64 v=(B[w]%210 + r)%210; if(v%2==0||v%3==0||v%5==0||v%7==0) g=0; }
        if(g) ok[no++]=r; }
      if(!no) continue;
      i64 tmin=-(k-7), tmax=k-7; if(j==0){tmin=-(k-7);} 
      for(int q=0;q<no;q++){ i64 t=tmin + (( (ok[q]- (tmin%210+210)%210) %210)+210)%210;
        for(;t<=tmax;t+=210){ cand++;
          int g=1; for(int a=0;a<NP&&g;a++){int p=SP[a]; if(bad[a][k%p][((t%p)+p)%p][j]) g=0;}
          if(!g) continue;
          int ok2=1; for(int w=0;w<12&&ok2;w++){ mrt++; if(!mr(B[w]+(u64)t)) ok2=0; }
          if(!ok2) continue;
          u64 c=base(k,j)+(u64)t; found++;
          printf("LOSANGE centre=%llu k=%lld cote=%d t=%lld\n",(unsigned long long)c,(long long)k,j,(long long)t); fflush(stdout);
        } }
    }
    if(k%500000==0){fprintf(stderr,"k=%lld cand=%lld mr=%lld trouves=%lld\n",(long long)k,cand,mrt,found);}
  }
  fprintf(stderr,"fin k=%lld cand=%lld mr=%lld trouves=%lld\n",(long long)K1,cand,mrt,found);
}
