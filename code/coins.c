// Losanges de 13 cases près des coins de la spirale (complète losange.c, qui ne couvre que |t| <= k-7).
// Pour chaque anneau k et chaque coin, centres de l'anneau k à distance <= 9 du coin ; test des 12 murs puis des 13 cases.
// Usage : ./coins KMIN KMAX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isp(u64 n){ if(n<2)return 0; static const u64 P[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%P[i]==0)return n==P[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(P[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static i64 ab(i64 a){return a<0?-a:a;}
static u64 num(i64 x,i64 y){ if(x==0&&y==0) return 1; i64 u=x-y,v=x+y;
  if(u>=0&&v>0) return (u64)(4*x*x-3*x+y+1);
  if(u<0&&v>=0) return (u64)(4*y*y-y-x+1);
  if(u<=0&&v<0) return (u64)(4*x*x-x-y+1);
  return (u64)(4*y*y-3*y+x+1);}
static const int WX[12]={0,0,1,-1,1,-1,1,-1,2,-2,2,-2}, WY[12]={3,-3,2,2,-2,-2,0,0,1,1,-1,-1};
int main(int argc,char**argv){ i64 K0=atoll(argv[1]),K1=atoll(argv[2]); long long tests=0,found=0;
  int test=(argc>3); // ./coins X Y test : teste le seul centre (X,Y)
  // murs : |dx|+|dy| = 3 avec |dx|,|dy| <= 2, plus (±3,0),(0,±3)
  int wx[12],wy[12],nw=0; for(int dx=-3;dx<=3;dx++)for(int dy=-3;dy<=3;dy++){int m=ab(dx)+ab(dy); if(m==3&&!(ab(dx)==3&&dy!=0)&&!(ab(dy)==3&&dx!=0)){wx[nw]=dx;wy[nw]=dy;nw++;}}
  if(nw!=12){fprintf(stderr,"nw=%d\n",nw);return 1;}
  if(test){ i64 x=K0,y=K1; int ok=1; for(int w=0;w<12&&ok;w++) if(!isp(num(x+wx[w],y+wy[w]))) ok=0;
    for(int a=-2;a<=2&&ok;a++)for(int b=-2;b<=2&&ok;b++) if(ab(a)+ab(b)<=2 && isp(num(x+a,y+b))) ok=0;
    printf("test centre=%llu ile=%d\n",(unsigned long long)num(x,y),ok); return 0; }
  for(i64 k=K0;k<=K1;k++){ const i64 cx[4]={k,-k,-k,k}, cy[4]={k,k,-k,-k};
    for(int c=0;c<4;c++) for(int dx=-9;dx<=9;dx++) for(int dy=-9;dy<=9;dy++){
      i64 x=cx[c]+dx,y=cy[c]+dy; i64 r=ab(x)>ab(y)?ab(x):ab(y); if(r!=k) continue;
      // éviter les doublons entre coins voisins (petits anneaux)
      int dup=0; for(int c2=0;c2<c;c2++){ if(ab(x-cx[c2])<=9&&ab(y-cy[c2])<=9) dup=1; } if(dup) continue;
      tests++; int ok=1;
      for(int w=0;w<12&&ok;w++){ u64 v=num(x+wx[w],y+wy[w]); if(v%2==0||v%3==0||v%5==0) ok=0; }
      if(!ok) continue;
      for(int w=0;w<12&&ok;w++) if(!isp(num(x+wx[w],y+wy[w]))) ok=0;
      if(!ok) continue;
      for(int a=-2;a<=2&&ok;a++)for(int b=-2;b<=2&&ok;b++) if(ab(a)+ab(b)<=2 && isp(num(x+a,y+b))) ok=0;
      if(!ok) continue;
      found++; printf("COIN centre=%llu x=%lld y=%lld k=%lld\n",(unsigned long long)num(x,y),(long long)x,(long long)y,(long long)k); fflush(stdout);
    }
    if(k%500000==0) fprintf(stderr,"k=%lld tests=%lld trouves=%lld\n",(long long)k,tests,found);
  }
  fprintf(stderr,"fin k=%lld tests=%lld trouves=%lld\n",(long long)K1,tests,found);
}
