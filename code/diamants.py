import sys
from admissible import forme, admissible_cote
from spiral import num
def diamant(r):
    # S = cases à distance L1 <= r d'un centre ; T = cases de S de même parité que le mur
    # on prend le centre en (c0,0) avec parité choisie pour que (0,0) soit dans T
    S=[(a,b) for a in range(-r,r+1) for b in range(-r,r+1) if abs(a)+abs(b)<=r]
    # le mur est à distance r+1 : T = cases à distance de parité r+1 (mod 2), et < r+1
    T=[(a,b) for a,b in S if (abs(a)+abs(b))%2==(r+1)%2]
    # translater pour que T contienne (0,0) avec somme paire
    a0,b0=T[0]
    return [(a-a0,b-b0) for a,b in T]
for r in range(1,int(sys.argv[1])+1):
    T=diamant(r); S,W=forme(T)
    bad,sS,sW=admissible_cote(T)
    print("rayon",r,"taille",sS,"murs",sW,"obstructions",bad,flush=True)
