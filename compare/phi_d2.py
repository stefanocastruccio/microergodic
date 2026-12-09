"""
Comparison 1 (d = 2, Matérn nu = 1/2): estimating the microergodic phi = s2 alpha^(2 nu).
  ours : localized least-squares jet estimator (only mu0 is microergodic in d = 2, gamma_1 = 2 > d/2), phi_hat = mu0_hat / C_nu
  MLE  : Zhang's (2004) consistent estimator: sigma^2 MLE with the range FIXED at the (wrong) value alpha_b,
         phi_hat = s2_hat(alpha_b) alpha_b^(2 nu); asymptotic sd phi sqrt(2/n).
Same replicates for both; exact simulation by Cholesky of the true covariance on the m x m grid (prewhitening uses the
periodic extension of the window only through interior points, so the field is simulated on (m+2q)^2 and cropped).
"""
import numpy as np, sys, time, os
from scipy.linalg import cho_factor, cho_solve
from scipy.spatial.distance import pdist, squareform
from scipy.stats import skew
from common import Cnu, matern_cov, Localized

d, nu, al, alb, phi = 2, 0.5, 4.0, 6.0, 1.0
ms = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [16, 32, 48]
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 500
s2 = phi/al**(2*nu); rng = np.random.default_rng(3)
print(f"d={d} nu={nu} alpha={al} (truth) alpha_b={alb} phi={phi}", flush=True)
for m in ms:
    L = Localized(m, d, q=1)
    # basis with unit leading spectral coefficient: b0 = Matérn(nu, alpha_b)/(alpha_b^(2nu) C_nu)
    B0 = L.Bvar(matern_cov(L.R, nu, alb, 1/(alb**(2*nu)*Cnu(nu, d))))
    H00 = len(B0); mu0 = phi*Cnu(nu, d)
    sd_ours_asym = phi*np.sqrt(L.kappa/H00)
    # grid points: the m x m window at spacing 1/m; simulate on the 2m x 2m periodic-free grid by Cholesky of the window only
    g = (np.arange(m) + 0.5)/m; X = np.stack(np.meshgrid(g, g, indexing='ij'), -1).reshape(-1, 2); D = squareform(pdist(X))
    Lt = np.linalg.cholesky(matern_cov(D, nu, al, s2) + 1e-12*np.eye(m*m))
    Rb = cho_factor(matern_cov(D, nu, alb, 1.0) + 1e-12*np.eye(m*m))
    n = m*m; po, pm = [], []; t0 = time.time()
    for r in range(reps):
        y = Lt @ rng.standard_normal(m*m)
        pm.append(float(y @ cho_solve(Rb, y))/n*alb**(2*nu))
        Yf = np.zeros((L.M,)*d); Yf[:m, :m] = y.reshape(m, m)    # taper vanishes on the outer 2q points: no wrap-around used
        I = L.coeffs(Yf); po.append(np.mean(I/B0)/Cnu(nu, d))
    po, pm = np.array(po), np.array(pm)
    print(f"m={m:3d} n={n:5d} nfreq={H00:6d} kappa={L.kappa:.2f} | ours: mean {po.mean():.4f} sd {po.std():.4f} (asym {sd_ours_asym:.4f}) skew {skew(po):+.2f} "
          f"| MLE(alpha fixed): mean {pm.mean():.4f} sd {pm.std():.4f} (asym {phi*np.sqrt(2/n):.4f}) | sd ratio ours/MLE {po.std()/pm.std():.2f} "
          f"| {(time.time()-t0)/reps:.3f}s/rep", flush=True)
