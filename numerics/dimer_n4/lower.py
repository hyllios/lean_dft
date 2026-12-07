from fractions import Fraction as Fr
import numpy as np
t,U=Fr(1),Fr(4)
H0=[[U,-t,-t,0],[-t,0,0,-t],[-t,0,0,-t],[0,-t,-t,U]]
occ=[[2,1,1,0],[0,1,1,2]]
def ldl(M):
    n=len(M); A=[r[:] for r in M]; L=[[Fr(int(i==j)) for j in range(n)] for i in range(n)]; D=[]
    for k in range(n):
        D.append(A[k][k])
        if A[k][k]<=0: return None
        for i in range(k+1,n):
            L[i][k]=A[i][k]/A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]-=L[i][k]*A[k][j]
    return L,D
for q in [Fr(57,20),Fr(285,100),Fr(2852,1000)]:
    v=[-q,Fr(0)]
    H=[[H0[i][j]+(sum(v[s]*occ[s][i] for s in range(2)) if i==j else 0) for j in range(4)] for i in range(4)]
    E=np.linalg.eigvalsh(np.array(H,float))[0]
    for e in [Fr(-6417,1000), Fr(int(E*10**5)-1,10**5), Fr(int(E*10**4)-1,10**4)]:
        M=[[H[i][j]-(e if i==j else 0) for j in range(4)] for i in range(4)]
        r=ldl(M)
        print(float(q),E,float(e), "lo=",float(e+5*q/4), "PSD" if r else "fail", r[1] if r else "")
print("----")
q=Fr(57,20); e=Fr(-7957,2000)
H=[[4-2*q,-1,-1,0],[-1,-q,0,-1],[-1,0,-q,-1],[0,-1,-1,4]]
M=[[H[i][j]-(e if i==j else 0) for j in range(4)] for i in range(4)]
L,D=ldl(M); print("D",D)
for k in range(4): print(k, [str(L[i][k]) for i in range(4)])
p1=[Fr(x,86) for x in (45,51,51,13)]; p2=[Fr(x,333) for x in (172,199,198,50)]
def qf0(p):
    H0=[[4,-1,-1,0],[-1,0,0,-1],[-1,0,0,-1],[0,-1,-1,4]]
    return sum(p[i]*H0[i][j]*p[j] for i in range(4) for j in range(4))
lam=Fr(42527,49520)
for p in (p1,p2): print(sum(x*x for x in p), 2*p[0]**2+p[1]**2+p[2]**2, p[1]**2+p[2]**2+2*p[3]**2, qf0(p))
print("ub", lam*qf0(p1)+(1-lam)*qf0(p2), float(lam*qf0(p1)+(1-lam)*qf0(p2)), lam*(2*p1[0]**2+p1[1]**2+p1[2]**2)+(1-lam)*(2*p2[0]**2+p2[1]**2+p2[2]**2))
