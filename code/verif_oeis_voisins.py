# Recalcule l'île avec la fonction de voisinage neib() du programme d'OEIS A341541 (Ya-Ping Lu).
import sys
from math import isqrt
from sympy import isprime
def neib(m):
    if m == 1: return [4, 6, 8, 2]
    # ceil((sqrt(m)+1)/2) exact : plus petit n tel que 2n-1 >= sqrt(m), i.e. (2n-1)^2 >= m
    lo, hi = 1, isqrt(m) + 2
    while lo < hi:
        mid = (lo + hi) // 2
        if (2*mid - 1)**2 >= m: hi = mid
        else: lo = mid + 1
    n = lo
    z1 = 4*n*n - 12*n + 10; z2 = 4*n*n - 10*n + 7; z3 = 4*n*n - 8*n + 5
    z4 = 4*n*n - 6*n + 3; z5 = 4*n*n - 4*n + 1
    if m == z1:             return [m + 1, m - 1, m + 8*n - 9, m + 8*n - 7]
    elif z1 < m < z2: return [m + 1, m - 8*n + 15, m - 1, m + 8*n - 7]
    elif m == z2:           return [m + 8*n - 5, m + 1, m - 1, m + 8*n - 7]
    elif z2 < m < z3: return [m + 8*n - 5, m + 1, m - 8*n + 13, m - 1]
    elif m == z3:           return [m + 8*n - 5, m + 8*n - 3, m + 1, m - 1]
    elif z3 < m < z4: return [m - 1, m + 8*n - 3, m + 1, m - 8*n + 11]
    elif m == z4:           return [m - 1, m + 8*n - 3, m + 8*n - 1, m + 1]
    elif z4 < m < z5: return [m - 8*n + 9, m - 1, m + 8*n - 1, m + 1]
    elif m == z5:           return [m - 8*n + 9, m - 1, m + 8*n - 1, m + 1]
for c in map(int, sys.argv[1:] or ["17758354335566", "1017680554182029066"]):
    seen = {c}; pile = [c]
    while pile and len(seen) <= 200:
        m = pile.pop()
        for q in neib(m):
            if q not in seen and not isprime(q): seen.add(q); pile.append(q)
    murs = {q for m in seen for q in neib(m) if q not in seen}
    print(c, "composante", len(seen), "murs", len(murs), "tous premiers", all(isprime(q) for q in murs))
