from spiral import *
c=1017680554182029066
cx,cy=coord(c); print("centre",cx,cy)
inter=[(dx,dy) for dx in range(-3,4) for dy in range(-3,4) if abs(dx)+abs(dy)<=2]
wall=[(dx,dy) for dx in range(-4,5) for dy in range(-4,5) if abs(dx)+abs(dy)==3 and not(abs(dx)==3 or abs(dy)==3) or (abs(dx)+abs(dy)==3 and (dx==0 or dy==0))]
wall=sorted(set(wall))
I=set(inter)
W=set()
for (a,b) in I:
  for d in [(1,0),(-1,0),(0,1),(0,-1)]:
    q=(a+d[0],b+d[1])
    if q not in I: W.add(q)
print(len(I),len(W))
for p in sorted(I): v=num(cx+p[0],cy+p[1]); print("I",p,v,isprime(v),[q for q in (2,3,5,7) if v%q==0])
for p in sorted(W): v=num(cx+p[0],cy+p[1]); print("W",p,v,isprime(v))
