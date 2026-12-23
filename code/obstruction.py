# Pour chaque forme d'île (T = cases impaires, S = T + voisines, W = mur),
# cherche toutes les positions (anneaux R1..R2) où aucun mur n'est divisible par 3, 5 ou 7.
import sys
from spiral import num
from admissible import formes, forme
PR=tuple(int(t) for t in sys.argv[5].split(","));R1,R2=int(sys.argv[2]),int(sys.argv[3]); nmax=int(sys.argv[1]); smax=int(sys.argv[4])
F=formes(nmax)
for n in range(1,nmax+1):
    for T in sorted(F[n]):
        S,W=forme(T)
        if len(S)>smax: continue
        libres=[]
        for X in range(-R2,R2+1):
            for Y in range(-R2,R2+1):
                if max(abs(X),abs(Y))<R1: continue
                if num(X,Y)%2==0: continue  # (0,0) de T doit être impaire
                ok=True
                for p in PR:
                    if any(num(X+a,Y+b)%p==0 for a,b in W): ok=False;break
                if ok: libres.append((X,Y))
        print(len(S),len(W),T,"positions sans obstruction:",len(libres),libres[:6],flush=True)
