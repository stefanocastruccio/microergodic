"""
Unknown smoothness (paper, heuristic variant of Theorem 4): d = 1 Monte Carlo.
Truth : K = s2[(1-w) Matern(nu1, alpha) + w Matern(nu1+gap, alpha)], s2 = 1/(1-w); jet orders gamma = (0, 2 gap), beta = nu1 + 1/2.
Basis : b0 = Matern(nu, alpha_b), b1 = Matern(nu + gap, alpha_b), for the smoothness nu treated as UNKNOWN (beta = nu + 1/2).
Data  : X_k = localized Fourier coefficients on a grid of n points in [0,1], k = 2 pi j, j = 1..J (J = n/4).
Model : E|X_k|^2 = mu0 B0(k; beta) + mu1 B1(k; beta) + remainder, B_j computed EXACTLY on the grid for each beta on a fixed grid.
Estimators:
  known beta   : OLS of Z_k = |X_k|^2 / B0(k; beta_true) on (1, B1/B0)            [Theorem 3]
  unknown beta : pilot beta from the Whittle profile over the beta grid, then Gauss-Newton iterations of the weighted
                 nonlinear least squares  sum_k (|X_k|^2 - mu0 B0(beta) - mu1 B1(beta))^2 / B0(beta_pilot)^2,
                 with B_j(beta) interpolated (cubic) on the grid                          [heuristic variant of Theorem 4]
Prediction: Var ~ mu0^2 kappa H^-1, with H built from the regressors (a0, a1) for known beta and (a0, a1, l) with
  l(k) = sum_j mu_j dB_j/dbeta / B0 for unknown beta.  Reported: sd ratio unknown/known for mu1, MC vs predicted.
"""
import numpy as np, sys, time
from scipy.special import kv, gamma as G
from scipy.interpolate import CubicSpline
from scipy.stats import skew, kstest

def matern(D, nu, alpha):
    x = alpha*D; out = np.ones_like(x); m = x > 0
    out[m] = 2**(1-nu)/G(nu)*x[m]**nu*kv(nu, x[m]); return out
def C1(nu): return G(nu+0.5)/(np.sqrt(np.pi)*G(nu))   # d=1 spectral constant

n = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
nu1, w, al, alb = 0.5, 0.3, 2.0, 1.0
gap = float(sys.argv[3]) if len(sys.argv) > 3 else 0.2
jmin = int(sys.argv[4]) if len(sys.argv) > 4 else 1
s2 = 1/(1-w)
t = (np.arange(n)+0.5)/n; D = np.abs(t[:, None]-t[None, :])
chi = np.exp(-1/np.maximum(1-(2*t-1)**2, 1e-300)); chi[(2*t-1)**2 >= 1] = 0
kappa = (chi**4).mean()/((chi**2).mean())**2
J0 = n//4; j = np.arange(jmin, J0+1); J = len(j); F = chi[None, :]*np.exp(-2j*np.pi*j[:, None]*t[None, :])/n

def Bdiag(K): return np.real(np.einsum('ij,ij->i', F @ K, F.conj()))
def basis(nu):   # unit leading spectral coefficients: b0 ~ |w|^-(2nu+1), b1 ~ |w|^-(2nu+1.2)
    K0 = matern(D, nu, alb)/(alb**(2*nu)*C1(nu)); K1 = matern(D, nu+gap, alb)/(alb**(2*nu+2*gap)*C1(nu+gap))
    return Bdiag(K0), Bdiag(K1)

# truth and true jet coefficients in the basis at the true smoothness
Kt = s2*((1-w)*matern(D, nu1, al) + w*matern(D, nu1+gap, al))
mu_true = np.array([s2*(1-w)*al**(2*nu1)*C1(nu1), s2*w*al**(2*nu1+2*gap)*C1(nu1+gap)])
L = np.linalg.cholesky(Kt + 1e-12*np.eye(n))

# beta grid (in nu): fixed, data independent
nus = np.linspace(nu1-0.3, nu1+0.3, 61)
t0 = time.time(); Bg = np.array([basis(v) for v in nus])   # (31, 2, J)
print(f"n={n} jmin={jmin} J={J} kappa={kappa:.3f}; basis grid {len(nus)} pts in {time.time()-t0:.0f}s; true mu={mu_true}", flush=True)
spl = [CubicSpline(nus, Bg[:, i, :], axis=0) for i in range(2)]
def B(nu): return spl[0](nu), spl[1](nu)
def dB(nu): return spl[0](nu, 1), spl[1](nu, 1)

B0t, B1t = B(nu1)
A_known = np.stack([np.ones(J), B1t/B0t], 1); Hk = A_known.T @ A_known; Pk = np.linalg.solve(Hk, A_known.T)
d0, d1 = dB(nu1); ell = (mu_true[0]*d0 + mu_true[1]*d1)/B0t
A_unk = np.stack([np.ones(J), B1t/B0t, ell], 1); Hu = A_unk.T @ A_unk
pred_known = np.sqrt(mu_true[0]**2*kappa*np.linalg.inv(Hk)[1, 1])
pred_unk = np.sqrt(mu_true[0]**2*kappa*np.linalg.inv(Hu)[1, 1])
pred_beta = np.sqrt(mu_true[0]**2*kappa*np.linalg.inv(Hu)[2, 2])

def fit_unknown(I):
    # pilot: Whittle profile over the grid (linear LS for mu at each grid nu)
    best, nup = np.inf, nus[0]
    for g, v in enumerate(nus):
        b0, b1 = Bg[g]; A = np.stack([b0, b1], 1)/b0[:, None]; mu = np.linalg.lstsq(A, I/b0, rcond=None)[0]
        vv = mu[0]*b0 + mu[1]*b1
        if np.all(vv > 0):
            ll = np.sum(np.log(vv) + I/vv)
            if ll < best: best, nup = ll, v
    b0p = B(nup)[0]; th = np.r_[np.linalg.lstsq(np.stack(B(nup), 1)/b0p[:, None], I/b0p, rcond=None)[0], nup]
    for _ in range(6):   # Gauss-Newton, fixed weights 1/B0(pilot)^2
        b0, b1 = B(th[2]); e0, e1 = dB(th[2])
        r = (I - th[0]*b0 - th[1]*b1)/b0p
        Jm = np.stack([b0, b1, th[0]*e0 + th[1]*e1], 1)/b0p[:, None]
        step = np.linalg.lstsq(Jm, r, rcond=None)[0]; th = th + step
        th[2] = np.clip(th[2], nus[0], nus[-1])
        if abs(step[2]) < 1e-7: break
    return th

rng = np.random.default_rng(7); Ek, Eu = [], []
t0 = time.time()
for b in range(0, reps, 100):
    Y = L @ rng.standard_normal((n, min(100, reps-b)))
    Iall = np.abs(F @ Y)**2
    for c in range(Iall.shape[1]):
        I = Iall[:, c]
        Ek.append(Pk @ (I/B0t)); Eu.append(fit_unknown(I))
Ek, Eu = np.array(Ek), np.array(Eu)
print(f"{reps} reps in {time.time()-t0:.0f}s")
print(f"mu1  known beta  : mean {Ek[:,1].mean():.4f} (true {mu_true[1]:.4f})  MC sd {Ek[:,1].std():.4f}  predicted {pred_known:.4f}")
print(f"mu1  unknown beta: mean {Eu[:,1].mean():.4f}                    MC sd {Eu[:,1].std():.4f}  predicted {pred_unk:.4f}")
print(f"sd ratio unknown/known for mu1: MC {Eu[:,1].std()/Ek[:,1].std():.3f}  predicted {pred_unk/pred_known:.3f}")
print(f"nu_hat: mean {Eu[:,2].mean():.4f} (true {nu1})  MC sd {Eu[:,2].std():.4f}  predicted {pred_beta:.4f}  "
      f"| at grid edge: {np.mean((Eu[:,2] <= nus[0]+1e-9) | (Eu[:,2] >= nus[-1]-1e-9)):.3f}")
def rsd(x): q = np.percentile(x, [25, 75]); return (q[1]-q[0])/1.349
print(f"robust sd (IQR/1.349): mu1 known {rsd(Ek[:,1]):.4f}  mu1 unknown {rsd(Eu[:,1]):.4f}  nu_hat {rsd(Eu[:,2]):.4f} | median nu_hat {np.median(Eu[:,2]):.4f} median mu1 unknown {np.median(Eu[:,1]):.4f}")
np.save(f"unknown_beta_d1_n{n}_g{2*gap:.1f}_j{jmin}.npy", {"known": Ek, "unknown": Eu, "mu_true": mu_true})
print(f"mu1 unknown: skew {skew(Eu[:,1]):+.2f} KS p={kstest((Eu[:,1]-Eu[:,1].mean())/Eu[:,1].std(),'norm').pvalue:.3f}")
