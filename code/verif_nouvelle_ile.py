# Vérifie l'île trouvée par losange.c (23/12/2026) : 13 non-premiers, 12 murs premiers, composante exacte.
import sys
from sympy import isprime
from spiral import num, coord
c=int(sys.argv[1]) if len(sys.argv)>1 else 17758354335566
cx,cy=coord(c); print("centre",c,"coordonnees",cx,cy,"verif",num(cx,cy)==c)
# composante des non-premiers contenant le centre (arrêt au-delà de 200 cases)
seen={(cx,cy)}; pile=[(cx,cy)]
while pile and len(seen)<=200:
    x,y=pile.pop()
    for d in ((1,0),(-1,0),(0,1),(0,-1)):
        q=(x+d[0],y+d[1])
        if q not in seen and not isprime(num(*q)): seen.add(q); pile.append(q)
print("taille de la composante",len(seen))
murs=set()
for (x,y) in seen:
    for d in ((1,0),(-1,0),(0,1),(0,-1)):
        q=(x+d[0],y+d[1])
        if q not in seen: murs.add(q)
for p in sorted(seen): v=num(*p); print("I",(p[0]-cx,p[1]-cy),v,[q for q in (2,3,5,7) if v%q==0])
for p in sorted(murs): v=num(*p); print("W",(p[0]-cx,p[1]-cy),v,isprime(v))
print("murs",len(murs),"tous premiers",all(isprime(num(*p)) for p in murs))
