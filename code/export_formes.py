import sys
from admissible import formes, forme
nmax=int(sys.argv[1])
F=formes(nmax)
with open(sys.argv[2],"w") as f:
    for n in range(1,nmax+1):
        for T in sorted(F[n]):
            S,W=forme(T)
            f.write("%d %d %d "%(len(S),len(T),len(W))+" ".join("%d %d"%w for w in sorted(W))+" | "+" ".join("%d %d"%t for t in T)+"\n")
