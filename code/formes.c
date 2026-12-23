// Pour chaque forme (fichier de export_formes.py) : obstruction modulo 3, 5, 7
// (a) position générique sur un côté (paramètres k, h modulo p) ; (b) positions près des diagonales, anneaux R1..R2.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef int64_t i64;
static i64 num(i64 x,i64 y){ i64 k= llabs(x)>llabs(y)?llabs(x):llabs(y); if(!k)return 1; i64 m=(2*k-1)*(2*k-1);
  if(x==k&&y>-k) return m+(y+k); if(y==k) return m+2*k+(k-x); if(x==-k) return m+4*k+(k-y); return m+6*k+(x+k);}
int W[400][2],nw,T[100][2],nt;
static int libre(i64 X,i64 Y,const int*P,int np){ if(num(X,Y)%2==0) return 0; for(int j=0;j<np;j++){int p=P[j]; for(int i=0;i<nw;i++) if(num(X+W[i][0],Y+W[i][1])%p==0) return 0;} return 1;}
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); int R1=atoi(argv[2]),R2=atoi(argv[3]),D=atoi(argv[4]);
  static const int P3[]={3,5,7}; char line[20000];
  long tot=0,gen=0,diag=0;
  while(fgets(line,sizeof line,f)){ int sS,sT; char*p=line; int off; sscanf(p,"%d %d %d%n",&sS,&sT,&nw,&off); p+=off;
    for(int i=0;i<nw;i++){sscanf(p,"%d %d%n",&W[i][0],&W[i][1],&off);p+=off;}
    tot++;
    // (a) générique : côté droit, k grand, chaque p séparément
    int ga=1; for(int j=0;j<3;j++){ int pp=P3[j],ok=0; for(int a=0;a<2*pp&&!ok;a++)for(int b=0;b<2*pp&&!ok;b++){ i64 X=100003+a,Y=17+b; if(num(X,Y)%2==0)continue; int z=0; for(int i=0;i<nw;i++) if(num(X+W[i][0],Y+W[i][1])%pp==0){z=1;break;} if(!z)ok=1;} if(!ok){ga=0;break;} }
    if(ga){ gen++; printf("GENERIQUE %s",line); }
    // (b) près des diagonales
    int found=0; i64 fx=0,fy=0;
    for(i64 r=R1;r<=R2&&!found;r++) for(i64 s=-D;s<=D&&!found;s++){
      i64 c[8][2]={{r,r+s},{r+s,r},{-r,r+s},{-r-s,r},{r,-r-s},{r+s,-r},{-r,-r-s},{-r-s,-r}};
      for(int q=0;q<8&&!found;q++) if(libre(c[q][0],c[q][1],P3,3)){found=1;fx=c[q][0];fy=c[q][1];}
    }
    if(found){diag++; printf("DIAGONALE (%lld,%lld) %s",(long long)fx,(long long)fy,line);}
  }
  fprintf(stderr,"formes=%ld generiques=%ld diagonales=%ld\n",tot,gen,diag);
}
