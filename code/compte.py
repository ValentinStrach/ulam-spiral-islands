import sys
from admissible import formes, forme, admissible_cote
nmax=int(sys.argv[1])
F=formes(nmax)
from collections import defaultdict
par=defaultdict(lambda:[0,0]); ex={}
for n in range(1,nmax+1):
    for T in F[n]:
        bad,sS,sW=admissible_cote(T)
        par[sS][0 if bad else 1]+=1
        if not bad and sS not in ex: ex[sS]=(sW,T)
for s in sorted(par): print("taille",s,"admissibles",par[s][1],"bloquees",par[s][0], ex.get(s,""))
