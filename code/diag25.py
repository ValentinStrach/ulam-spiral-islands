from spiral import num
from sympy import primerange
L=open('/tmp/ulam/c/formes8_res.txt').read().splitlines()
for l in L:
    if not l.startswith('DIAGONALE') or ' 25 8 ' not in l: continue
    xy=l.split(')')[0].split('(')[1]; X,Y=map(int,xy.split(','))
    rest=l.split(') ')[1]
    a=rest.split('|')[0].split(); nW=int(a[2]); W=[(int(a[3+2*i]),int(a[4+2*i])) for i in range(nW)]
    T=[int(t) for t in rest.split('|')[1].split()]; T=list(zip(T[::2],T[1::2]))
    # direction de glissement le long de la diagonale
    sx=1 if X>0 else -1; sy=1 if Y>0 else -1
    bad=[]
    for p in primerange(2,80):
        ok=False
        for t in range(0,2*p*2,2):  # glisser de (2t) pour garder la parité
            x0=X+sx*t; y0=Y+sy*t
            if num(x0,y0)%2==0: continue
            if all(num(x0+u,y0+v)%p!=0 for u,v in W) if p>2 else all(num(x0+u,y0+v)%2==1 for u,v in W): ok=True;break
        if not ok: bad.append(p)
    print((X,Y),'T=',T,'murs',nW,'obstructions p<80 :',bad)
    # dessin
    S=set(T)
    for a_,b_ in T:
        for d in ((1,0),(-1,0),(0,1),(0,-1)): S.add((a_+d[0],b_+d[1]))
    Ws=set(W)
    for yy in range(max(b for a,b in S|Ws),min(b for a,b in S|Ws)-1,-1):
        print(''.join('#' if (xx,yy) in Ws else ('o' if (xx,yy) in S else '.') for xx in range(min(a for a,b in S|Ws),max(a for a,b in S|Ws)+1)))
