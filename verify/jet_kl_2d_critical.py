# d=2 critical case: P1=Matern(0.5,alpha=2), P2=s2[(1-w)Matern(0.5)+w Matern(1.0)], gamma=2(nu2-nu1)=1=d/2.
# Prediction: dKL/dlog n -> eps^2/(16 pi), eps = w/(1-w) * C_{nu2} alpha^{2nu2}/(C_{nu1} alpha^{2nu1}), C_nu=nu/pi (d=2).
import numpy as np
from jet_kl import matern, kl
from scipy.spatial.distance import pdist, squareform
w, al = 0.3, 2.0
eps = w/(1-w)*(1.0/0.5)*al**(2*1.0-2*0.5); print("predicted slope per log n:", eps**2/(16*np.pi))
ms = [10, 14, 20, 28, 40, 56]; v = []
for m in ms:
    g = np.linspace(0,1,m); X = np.stack(np.meshgrid(g,g,indexing='ij'),-1).reshape(-1,2); D = squareform(pdist(X))
    M1 = matern(D,0.5,al); S2 = (1/(1-w))*((1-w)*M1 + w*matern(D,1.0,al)); v.append(kl(M1,S2))
    print(m*m, v[-1], flush=True)
n = np.array(ms,float)**2; print("slopes dKL/dlog n:", np.round(np.diff(v)/np.diff(np.log(n)),4))
