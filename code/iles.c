// Recherche des îles de non-premiers entourées de premiers dans la spirale d'Ulam.
// Usage: ./iles K CAP  (anneaux 1..K, taille max d'île CAP)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static uint8_t *comp; static u64 N; // comp[i]=1 si 2i+1 composé, i< N/2
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int mr(u64 n){ if(n<2)return 0; static const u64 P[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%P[i]==0)return n==P[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(P[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static int isp(u64 n){ if(n<2)return 0; if(n==2)return 1; if(!(n&1))return 0; if(n<N) return !comp[n>>1]; return mr(n);}
static u64 num(i64 x,i64 y){ i64 k= llabs(x)>llabs(y)?llabs(x):llabs(y); if(!k)return 1; u64 m=(u64)(2*k-1)*(2*k-1);
  if(x==k&&y>-k) return m+(y+k); if(y==k) return m+2*k+(k-x); if(x==-k) return m+4*k+(k-y); return m+6*k+(x+k);}
#define HS (1<<16)
static i64 hx[HS],hy[HS]; static char hu[HS]; static int hlist[HS],hn;
static int hins(i64 x,i64 y){ u64 h=((u64)x*0x9E3779B97F4A7C15ULL ^ (u64)y*0xC2B2AE3D27D4EB4FULL)>>48; while(hu[h]){ if(hx[h]==x&&hy[h]==y) return 0; h=(h+1)&(HS-1);} hu[h]=1;hx[h]=x;hy[h]=y;hlist[hn++]=h;return 1;}
static void hclear(){for(int i=0;i<hn;i++)hu[hlist[i]]=0;hn=0;}
static i64 qx[HS],qy[HS];
// renvoie taille si composante finie <=cap sans 1, sinon 0 ; minv = plus petite valeur
static int bfs(i64 x0,i64 y0,int cap,u64*minv,int*nw){ hclear(); int h=0,t=0; qx[t]=x0;qy[t]=y0;t++;hins(x0,y0); u64 mn=num(x0,y0); int walls=0;
  static const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
  while(h<t){ i64 x=qx[h],y=qy[h];h++; for(int d=0;d<4;d++){ i64 a=x+dx[d],b=y+dy[d]; u64 v=num(a,b); if(isp(v)) continue; if(v==1){return 0;} if(hins(a,b)){ if(t>=cap) return 0; qx[t]=a;qy[t]=b;t++; if(v<mn)mn=v;}}}
  // compter les murs
  hclear(); for(int i=0;i<t;i++)hins(qx[i],qy[i]); int base=hn; for(int i=0;i<t;i++)for(int d=0;d<4;d++){i64 a=qx[i]+dx[d],b=qy[i]+dy[d]; if(hins(a,b)) walls++;}
  *minv=mn;*nw=walls;return t;}
int main(int argc,char**argv){ i64 K=atoll(argv[1]); int cap=atoi(argv[2]); N=(u64)(2*K+9)*(2*K+9)+10;
  comp=calloc(N/2+1,1); for(u64 i=3;i*i<N;i+=2) if(!comp[i>>1]) for(u64 j=i*i;j<N;j+=2*i) comp[j>>1]=1;
  fprintf(stderr,"crible ok N=%llu\n",(unsigned long long)N);
  for(i64 k=1;k<=K;k++){
    for(int side=0;side<4;side++) for(i64 s=-k+1;s<=k;s++){ i64 x,y; if(side==0){x=k;y=s;} else if(side==1){x=-s;y=k;} else if(side==2){x=-k;y=-s;} else {x=s;y=-k;}
      u64 v=num(x,y); if(isp(v)||v==1) continue;
      if(k>60){ if(!(v&1)) continue; // t impair, sommet de T dans une des 4 directions
        int f= (isp(num(x-1,y+1))&&isp(num(x+1,y+1))&&isp(num(x,y+2)));
        if(!f) continue; }
      u64 mn; int nw; int sz=bfs(x,y,cap,&mn,&nw); if(sz && mn==v || (sz && k<=60 && mn==v)) printf("ile taille=%d murs=%d min=%llu x=%lld y=%lld\n",sz,nw,(unsigned long long)mn,(long long)x,(long long)y);
      else if(sz && k>60){ printf("ile taille=%d murs=%d min=%llu (depuis %lld,%lld)\n",sz,nw,(unsigned long long)mn,(long long)x,(long long)y);} }
  }
}
