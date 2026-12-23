from sympy import isprime
def num(x,y):
    # 1 at (0,0), 2 at (1,0), 3 at (1,1), counterclockwise
    k=max(abs(x),abs(y))
    if k==0: return 1
    m=(2*k-1)**2  # last number of ring k-1
    if x==k and y>-k: return m+ (y+k)
    if y==k: return m+2*k+(k-x)
    if x==-k: return m+4*k+(k-y)
    return m+6*k+(x+k)
def coord(n):
    if n==1: return (0,0)
    import math
    k=(math.isqrt(n-1)+1)//2
    while (2*k+1)**2<n: k+=1
    while k>0 and (2*k-1)**2>=n: k-=1
    m=(2*k-1)**2; d=n-m
    if d<=2*k: return (k,-k+d)
    d-=2*k
    if d<=2*k: return (k-d,k)
    d-=2*k
    if d<=2*k: return (-k,k-d)
    d-=2*k
    return (-k+d,-k)
for n in range(1,500):
    assert num(*coord(n))==n,n
