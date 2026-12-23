# Estimation heuristique (type Bateman-Horn) du nombre d'îles en losange de 13 cases jusqu'à N.
import math
from spiral import num
from sympy import primerange
T=[(1,1),(2,0),(2,2),(3,1)]
S=set(T)
for a,b in T:
    for d in ((1,0),(-1,0),(0,1),(0,-1)): S.add((a+d[0],b+d[1]))
W=sorted({(a+d[0],b+d[1]) for a,b in S for d in ((1,0),(-1,0),(0,1),(0,-1))}-S)
assert len(W)==12
# côté droit : num(k+dx, h+dy) = (2(k+dx)-1)^2 + (h+dy) + (k+dx) ; linéaire en h de coefficient 1
def q(k,dx,dy): return (2*(k+dx)-1)**2 + dy + (k+dx)
# T contient (1,1) : décalage pour que les cases de T soient impaires -> parité via p=2
def local(p):
    tot=0
    for k in range(p):
        if p==2:
            for h in range(2):
                if all((q(k,dx,dy)+h)%2==1 for dx,dy in W): tot+=1
        else:
            tot+= p-len({(-q(k,dx,dy))%p for dx,dy in W})
    return tot/p**2
C=1.0
for p in primerange(2,3000):
    C*=local(p)/(1-1/p)**12
print("constante singulière ~",C)
def I(N):  # intégrale de 2 à N de dv/ln(v)^12, par changement v=e^u
    a,b=math.log(1e3),math.log(N); n=20000; s=0
    for i in range(n):
        u=a+(i+.5)*(b-a)/n; s+=math.exp(u)/u**12
    return s*(b-a)/n
for e in (10,11,12,14,15,16,17,18,19,20):
    print("N=1e%d  îles attendues ~ %.3g"%(e,C*I(10**e)))
