import numpy as np
from scipy.optimize import minimize_scalar
t,U=1.0,4.0
H0=np.array([[U,-t,-t,0],[-t,0,0,-t],[-t,0,0,-t],[0,-t,-t,U]])
occ=np.array([[2,1,1,0],[0,1,1,2]],float)
rho=np.array([1.25,0.75])
def E(v):
    H=H0+np.diag(v@occ); w,V=np.linalg.eigh(H); return w[0],V[:,0],w
f=lambda dv: -(E(np.array([dv/2,-dv/2]))[0]-np.array([dv/2,-dv/2])@rho)
r=minimize_scalar(f,bounds=(-20,20),method='bounded',options={'xatol':1e-12})
dv=r.x; v=np.array([dv/2,-dv/2]); e,psi,w=E(v)
print("dv*",dv,"F",-r.fun,"spectrum",w,"psi",psi,"dens",occ@psi**2)
