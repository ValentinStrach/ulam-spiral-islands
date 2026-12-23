// Recherche segmentée des îles (taille>=2) : anneaux K0..K1, crible par tranches.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int mr(u64 n){ if(n<2)return 0; static const u64 P[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%P[i]==0)return n==P[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(P[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static uint8_t *seg; static u64 LO,HI; // seg[(n-LO)/2] for odd n in [LO,HI), LO odd

static int isp(u64 n){ if(n<2)return 0; if(n==2)return 1; if(!(n&1))return 0; if(n>=LO&&n<HI) return !seg[(n-LO)>>1]; return mr(n);}
static u64 num(i64 x,i64 y){ i64 k= llabs(x)>llabs(y)?llabs(x):llabs(y); if(!k)return 1; u64 m=(u64)(2*k-1)*(2*k-1);
  if(x==k&&y>-k) return m+(y+k); if(y==k) return m+2*k+(k-x); if(x==-k) return m+4*k+(k-y); return m+6*k+(x+k);}
#define HS (1<<16)
static i64 hx[HS],hy[HS]; static char hu[HS]; static int hlist[HS],hn;
static int hins(i64 x,i64 y){ u64 h=((u64)x*0x9E3779B97F4A7C15ULL ^ (u64)y*0xC2B2AE3D27D4EB4FULL)>>48; while(hu[h]){ if(hx[h]==x&&hy[h]==y) return 0; h=(h+1)&(HS-1);} hu[h]=1;hx[h]=x;hy[h]=y;hlist[hn++]=h;return 1;}
static void hclear(){for(int i=0;i<hn;i++)hu[hlist[i]]=0;hn=0;}
static i64 qx[HS],qy[HS];
static int bfs(i64 x0,i64 y0,int cap,u64*minv,int*nw){ hclear(); int h=0,t=0; qx[t]=x0;qy[t]=y0;t++;hins(x0,y0); u64 mn=num(x0,y0); int walls=0;
  static const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
  while(h<t){ i64 x=qx[h],y=qy[h];h++; for(int d=0;d<4;d++){ i64 a=x+dx[d],b=y+dy[d]; u64 v=num(a,b); if(isp(v)) continue; if(v==1){return 0;} if(hins(a,b)){ if(t>=cap) return 0; qx[t]=a;qy[t]=b;t++; if(v<mn)mn=v;}}}
  hclear(); for(int i=0;i<t;i++)hins(qx[i],qy[i]); for(int i=0;i<t;i++)for(int d=0;d<4;d++){i64 a=qx[i]+dx[d],b=qy[i]+dy[d]; if(hins(a,b)) walls++;}
  *minv=mn;*nw=walls;return t;}
static u64 *bp; static int nbp;
static void sieve(u64 lo,u64 hi){ // lo odd
  LO=lo;HI=hi; u64 n=(hi-lo)/2+1; memset(seg,0,n);
  for(int i=0;i<nbp;i++){u64 p=bp[i]; if(p*p>=hi)break; u64 s=(lo+p-1)/p*p; if(s<p*p)s=p*p; if(!(s&1))s+=p; for(u64 j=s;j<hi;j+=2*p) seg[(j-lo)>>1]=1;}
}
int main(int argc,char**argv){ i64 K0=atoll(argv[1]),K1=atoll(argv[2]); int cap=atoi(argv[3]); i64 CH=atoll(argv[4]);
  u64 top=(u64)(2*K1+9)*(2*K1+9); u64 r=(u64)sqrtl((long double)top)+2; uint8_t*s=calloc(r+1,1); bp=malloc(sizeof(u64)*r); nbp=0;
  for(u64 i=3;i<=r;i+=2){ if(!s[i]){bp[nbp++]=i; for(u64 j=i*i;j<=r;j+=2*i)s[j]=1;} }
  u64 maxw=0; for(i64 k=K0;k<=K1;k+=CH){i64 ke=k+CH-1; if(ke>K1)ke=K1; u64 lo=(u64)(2*(k-2)-1)*(2*(k-2)-1); u64 hi=(u64)(2*(ke+3)+1)*(2*(ke+3)+1); if(hi-lo>maxw)maxw=hi-lo;}
  seg=malloc(maxw/2+16);
  long cand=0;
  for(i64 kc=K0;kc<=K1;kc+=CH){ i64 ke=kc+CH-1; if(ke>K1)ke=K1; i64 kl=kc-2; if(kl<1)kl=1; u64 lo=(u64)(2*kl-1)*(2*kl-1); if(!(lo&1))lo++; u64 hi=(u64)(2*(ke+3)+1)*(2*(ke+3)+1)+1; sieve(lo,hi);
    for(i64 k=kc;k<=ke;k++) for(int side=0;side<4;side++) for(i64 ss=-k+1;ss<=k;ss++){ i64 x,y; if(side==0){x=k;y=ss;} else if(side==1){x=-ss;y=k;} else if(side==2){x=-k;y=-ss;} else {x=ss;y=-k;}
      u64 v=num(x,y); if(!(v&1)) continue; if(isp(v)) continue;
      if(!isp(num(x-1,y+1))) continue; if(!isp(num(x+1,y+1))) continue; if(!isp(num(x,y+2))) continue;
      cand++; u64 mn; int nw; int sz=bfs(x,y,cap,&mn,&nw); if(sz>=2) {printf("ile taille=%d murs=%d min=%llu (sommet %lld,%lld)\n",sz,nw,(unsigned long long)mn,(long long)x,(long long)y); fflush(stdout);} }
    fprintf(stderr,"k<=%lld cand=%ld\n",(long long)ke,cand);
  }
}
