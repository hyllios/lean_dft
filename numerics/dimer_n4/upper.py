from fractions import Fraction as Fr
from math import isqrt
import itertools
t,U=Fr(1),Fr(4)
H0=[[U,-t,-t,0],[-t,0,0,-t],[-t,0,0,-t],[0,-t,-t,U]]
def qf(p): return sum(p[i]*H0[i][j]*p[j] for i in range(4) for j in range(4))
psi=[0.52168984,0.59400312,0.59400312,0.14886334]
EXACT=-0.4159603819531916
cands=[]
for N in range(2,400):
    base=[round(N*x) for x in psi]
    for d in itertools.product(range(-2,3),repeat=4):
        n=[base[i]+d[i] for i in range(4)]
        if sum(x*x for x in n)==N*N and min(n)>0:
            p=[Fr(x,N) for x in n]; r0=2*p[0]**2+p[1]**2+p[2]**2
            cands.append((N,tuple(n),r0,qf(p)))
cands=list(set(cands))
lo=[c for c in cands if c[2]>Fr(5,4)]; hi=[c for c in cands if c[2]<Fr(5,4)]
best=None
for A in lo:
  for B in hi:
    lam=(Fr(5,4)-B[2])/(A[2]-B[2]); val=lam*A[3]+(1-lam)*B[3]
    if best is None or val<best[0]: best=(val,A,B,lam)
print(len(cands), float(best[0]), float(best[0])-EXACT, best)
