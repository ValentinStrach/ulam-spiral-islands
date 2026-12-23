# Admissibilité locale des formes d'îles (obstructions modulo p), position générique sur un côté.
import sys
from spiral import num
from sympy import primerange
D4=((1,0),(-1,0),(0,1),(0,-1))
DT=((1,1),(1,-1),(-1,1),(-1,-1),(2,0),(-2,0),(0,2),(0,-2))
def canon(T):
    mx=min(a for a,b in T); my=min(b for a,b in T)
    # translation par un vecteur de parité paire (x+y pair) pour garder la parité
    # on normalise en gardant la parité : décalage (mx,my) puis ajustement
    s=(mx+my)%2
    return tuple(sorted((a-mx+s,b-my) for a,b in T))
def forme(T):
    S=set(T)
    for a,b in T:
        for dx,dy in D4: S.add((a+dx,b+dy))
    W=set()
    for a,b in S:
        for dx,dy in D4:
            q=(a+dx,b+dy)
            if q not in S: W.add(q)
    return S,W
def admissible_cote(T,K0=10**5+3,H0=17):
    # T : cases impaires (coordonnées relatives, (0,0) impaire)
    S,W=forme(T)
    bad=[]
    for p in primerange(2,len(W)+3):
        found=False
        for i in range(2*p):
            for j in range(2*p):
                k=K0+i; h=H0+j
                # case (0,0) placée en (k,h) sur le côté droit ; parité : (0,0) doit être impaire
                if num(k,h)%2==0: continue
                if all(num(k+dx,h+dy)%p!=0 for dx,dy in W):
                    found=True;break
            if found:break
        if not found: bad.append(p)
    return bad,len(S),len(W)
def formes(nmax):
    seen={1:{canon([(0,0)])}}
    for n in range(2,nmax+1):
        s=set()
        for T in seen[n-1]:
            for a,b in T:
                for dx,dy in DT:
                    q=(a+dx,b+dy)
                    if q not in T: s.add(canon(list(T)+[q]))
        seen[n]=s
    return seen
if __name__=="__main__":
    nmax=int(sys.argv[1])
    F=formes(nmax)
    res=[]
    for n in range(1,nmax+1):
        for T in F[n]:
            bad,sS,sW=admissible_cote(T)
            res.append((sS,sW,n,bad,T))
    res.sort()
    from collections import defaultdict
    par=defaultdict(lambda:[0,0])
    for sS,sW,n,bad,T in res:
        par[sS][0 if bad else 1]+=1
    for s in sorted(par): print("taille",s,"admissibles",par[s][1],"bloquees",par[s][0])
    for sS,sW,n,bad,T in res:
        if not bad: print("plus petite admissible", sS, sW, T); break
    for sS,sW,n,bad,T in res[:12]: print(sS,sW,bad,T)
