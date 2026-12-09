"""
Monte Carlo check of Theorem 3 (asymptotic normality of the localized least-squares jet estimator), d=1.
Truth: K = s2[(1-w) Matern(0.5, alpha=2) + w Matern(nu2, alpha=2)], s2 = 1/(1-w)   (grid data on [0,1])
Jet:   f = mu0 |w|^-2 [C_.5] + mu1 |w|^-(2+gamma) [C_nu2] + O(|w|^-4),  gamma = 2(nu2-0.5)
       true mu0 = s2(1-w) alpha^1 = 2,  mu1 = s2 w alpha^(2 nu2)
Basis deliberately uses the WRONG range alpha_b = 1 (nuisance misspecified): b0 = Matern(0.5,1), b1 = Matern(nu2,1).
Estimator: OLS of |X_k|^2/B0(k) on (1, B1(k)/B0(k)), k = 2 pi j, j=1..J; X_k = localized Fourier coefficient.
Reports exact bias and exact sd (sandwich, from the true covariance), asymptotic sd (mu0^2 kappa [H^-1]),
and MC distribution of the standardized estimator.
"""
import numpy as np, sys
from scipy.special import kv, gamma as G
from scipy.stats import kstest, skew, kurtosis, shapiro
def matern(D, nu, alpha):
    x = alpha*D; out = np.ones_like(x); m = x > 0
    out[m] = 2**(1-nu)/G(nu)*x[m]**nu*kv(nu, x[m]); return out
nu2 = float(sys.argv[1]); reps = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
w, al = 0.3, 2.0; s2 = 1/(1-w); gam = 2*(nu2-0.5)
mu_true = np.array([s2*(1-w)*al**1.0, s2*w*al**(2*nu2)])
rng = np.random.default_rng(1)
print(f"nu2={nu2} gamma={gam} (d/2=0.5)  true mu = {mu_true}")
for n in [512, 2048, 8192]:
    t = (np.arange(n)+0.5)/n; D = np.abs(t[:, None]-t[None, :])
    chi = np.exp(-1/np.maximum(1-(2*t-1)**2, 1e-300)); chi[(2*t-1)**2 >= 1] = 0
    kappa = (chi**4).mean()/((chi**2).mean())**2
    J = n//4; j = np.arange(1, J+1)
    F = chi[None, :]*np.exp(-2j*np.pi*j[:, None]*t[None, :])/n           # J x n
    Kt = s2*((1-w)*matern(D, 0.5, al) + w*matern(D, nu2, al))
    B0 = np.real(np.einsum('ij,ij->i', F @ matern(D, 0.5, 1.0), F.conj()))
    B1 = np.real(np.einsum('ij,ij->i', F @ matern(D, nu2, 1.0), F.conj()))
    FK = F @ Kt; Sig = FK @ F.conj().T; Pi = FK @ F.T; v = np.real(np.diag(Sig))
    A = np.stack([np.ones(J), B1/B0], 1); H = A.T @ A; Hi = np.linalg.inv(H)
    Cz = (np.abs(Sig)**2 + np.abs(Pi)**2)/np.outer(B0, B0)
    mean = Hi @ A.T @ (v/B0); V = Hi @ A.T @ Cz @ A @ Hi
    Vasym = mu_true[0]**2*kappa*Hi
    Vref = kappa*(Hi @ A.T) @ np.diag((v/B0)**2) @ (A @ Hi)          # refined finite-N (Var Z_k ~ (v_k/B0_k)^2)
    x = np.array([0.5, 0.5-gam]); Gm = 2*np.sqrt(np.outer(x, x))/np.add.outer(x, x) if gam < 0.5 else np.eye(2)
    Vlim = mu_true[0]**2*kappa*np.linalg.inv(Gm)[1, 1]/H[1, 1]          # first-order limit of Theorem 3 at this D_N
    L = np.linalg.cholesky(Kt + 1e-12*np.eye(n))
    est = []
    for b in range(0, reps, 250):
        Y = L @ rng.standard_normal((n, min(250, reps-b)))
        Z = np.abs(F @ Y)**2/B0[:, None]
        est.append((Hi @ A.T @ Z).T)
    est = np.vstack(est)
    z = (est[:, 1]-mean[1])/np.sqrt(V[1, 1])
    print(f" n={n:5d} J={J:4d} | mu1: exact bias {mean[1]-mu_true[1]:+.4f}, exact sd {np.sqrt(V[1,1]):.4f}, "
          f"asymptotic sd {np.sqrt(Vasym[1,1]):.4f}, refined sd {np.sqrt(Vref[1,1]):.4f}, limit sd {np.sqrt(Vlim):.4f}, MC sd {est[:,1].std():.4f} | standardized: "
          f"skew {skew(z):+.3f} exkurt {kurtosis(z):+.3f} SW p={shapiro(z).pvalue:.3f} "
          f"| bias/sd {(mean[1]-mu_true[1])/np.sqrt(V[1,1]):+.3f} | mu0 sd {np.sqrt(V[0,0]):.2e}", flush=True)
