"""
Matern d = 4 with UNKNOWN smoothness, Whittle-likelihood version (paper, Section 4.2, Figure 1(b) and Table S2).
Same data and seeds as alpha_d4_unknown_nu.py; two estimators per replicate.
  known nu   : OLS on (1, B1/B0) at the true nu                                   (Corollary 2)
  unknown nu : nu estimated by maximizing the Whittle likelihood jointly with the jet (a profile over a nu grid as
               starting value, then continuous maximization), followed by ONE refinement step of the least-squares
               estimator, as in Theorem 4: a Gauss-Newton step for (mu0, mu1, nu) with weights 1/B0(nu_W)^2.
               Basis variances interpolated (cubic) in nu; alpha_hat^2 = alpha_b^2 - mu1/(beta_hat mu0).
"""
import numpy as np, sys, time
from scipy.interpolate import CubicSpline
from scipy.stats import skew, shapiro
from numpy.fft import rfftn, irfftn, fftn
from alpha_d4 import C, matern_cov, torus_dist, plateau, lap, d, BALL_C, TAPER_W

m = int(sys.argv[1]) if len(sys.argv) > 1 else 16
reps = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[0].endswith('alpha_d4_whittle_nu.py') else 200
nu, alpha_b, phi, K0, eps, q, simfac = 0.5, 6.0, 1.0, 2.0, 0.2, 1, 3
h = 1.0/m; M = 2*m; Ms = simfac*m
t = (np.arange(m)+0.5)*h; w = TAPER_W; assert w >= 2*q*h
c1 = plateau(np.clip((t-w)/(1-2*w), 0, 1), eps)
chi = c1[:, None, None, None]*c1[None, :, None, None]*c1[None, None, :, None]*c1[None, None, None, :]
pad = np.zeros((M,)*4); pad[:m, :m, :m, :m] = chi
Achi = irfftn(np.abs(rfftn(pad))**2, s=(M,)*4, axes=(0, 1, 2, 3)); R = torus_dist(M, h); Rs = torus_dist(Ms, h)
def Bvar(K): return np.real(fftn(lap(lap(K, q), q)*Achi))*h**8
jr = np.arange(-(m//2-1), m//2); J = np.stack(np.meshgrid(jr, jr, jr, jr, indexing='ij'), -1).reshape(-1, 4)
lex = np.zeros(len(J), bool); und = np.ones(len(J), bool)
for c in range(4): lex |= und & (J[:, c] > 0); und &= (J[:, c] == 0)
J = J[lex & (np.sqrt((J**2).sum(1)) >= K0) & (np.sqrt((J**2).sum(1)) <= BALL_C*m/2)]
idxM = tuple(((2*J) % M).T); idxm = tuple((J % m).T)
def basis(v):  # unit leading spectral coefficient: b0 ~ |w|^-(2v+4), b1 ~ |w|^-(2v+6)
    return (Bvar(matern_cov(R, v, alpha_b, 1/(alpha_b**(2*v)*C(v))))[idxM],
            Bvar(matern_cov(R, v+1, alpha_b, 1/(alpha_b**(2*v+2)*C(v+1))))[idxM])
nus = np.linspace(nu-0.25, nu+0.25, 51)
import os as _os
_cache = f'reps/ball_basis_m{m}_nu{nus[0]:.3f}_{nus[-1]:.3f}_{len(nus)}.npy'   # cached across restarts
t0 = time.time()
if _os.path.exists(_cache):
    Bg = np.load(_cache)
else:
    _os.makedirs('reps', exist_ok=True); Bg = np.array([basis(v) for v in nus]); np.save(_cache + '.tmp.npy', Bg); _os.replace(_cache + '.tmp.npy', _cache)
print(f"m={m} nfreq={len(J)} basis grid in {time.time()-t0:.0f}s", flush=True)
spl = [CubicSpline(nus, Bg[:, i, :], axis=0) for i in range(2)]
B = lambda v: (spl[0](v), spl[1](v)); dB = lambda v: (spl[0](v, 1), spl[1](v, 1))
B0t, B1t = B(nu); A = np.stack([np.ones(len(J)), B1t/B0t], 1); P = np.linalg.solve(A.T @ A, A.T)

from scipy.optimize import minimize

def whittle_negll(x, I):
    b0, b1 = B(x[2]); vv = x[0]*b0 + x[1]*b1
    if np.any(vv <= 0): return 1e300
    return np.sum(np.log(vv) + I/vv)

def fit_unknown(I):
    best, vp = np.inf, nus[0]
    for g, v in enumerate(nus):
        b0, b1 = Bg[g]; mu = np.linalg.lstsq(np.stack([b0, b1], 1)/b0[:, None], I/b0, rcond=None)[0]; vv = mu[0]*b0 + mu[1]*b1
        if np.all(vv > 0):
            ll = np.sum(np.log(vv) + I/vv)
            if ll < best: best, vp = ll, v
    b0p = B(vp)[0]; x0 = np.r_[np.linalg.lstsq(np.stack(B(vp), 1)/b0p[:, None], I/b0p, rcond=None)[0], vp]
    res = minimize(whittle_negll, x0, args=(I,), method='Nelder-Mead',
                   options=dict(xatol=1e-7, fatol=1e-9, maxiter=4000, maxfev=8000))
    vw = float(np.clip(res.x[2], nus[0], nus[-1]))           # Whittle estimate of nu (the preliminary estimate)
    b0w, b1w = B(vw)
    mu = np.linalg.lstsq(np.stack([b0w, b1w], 1)/b0w[:, None], I/b0w, rcond=None)[0]
    th = np.r_[mu, vw]
    e0, e1 = dB(vw)                                          # one Gauss-Newton (one-step) refinement
    Jm = np.stack([b0w, b1w, th[0]*e0 + th[1]*e1], 1)/b0w[:, None]
    th = th + np.linalg.lstsq(Jm, (I - th[0]*b0w - th[1]*b1w)/b0w, rcond=None)[0]
    th[2] = np.clip(th[2], nus[0], nus[-1])
    return th

if __name__ == '__main__':
    import os
    alphas = [float(a) for a in sys.argv[3].split(',')] if len(sys.argv) > 3 else [4.0, 8.0]
    os.makedirs('reps', exist_ok=True)
    for al in alphas:
        s2 = phi/al**(2*nu); lam = np.clip(rfftn(matern_cov(Rs, nu, al, s2)).real, 0, None); sq = np.sqrt(lam)
        fn = f'reps/ball_whittle_m{m}_a{int(al)}.txt'   # columns: known-nu estimate, unknown-nu estimate, nu_hat
        n0 = len(np.loadtxt(fn, ndmin=2)) if os.path.exists(fn) and os.path.getsize(fn) > 0 else 0
        t0 = time.time()
        with open(fn, 'a') as fh:
            for r in range(n0, reps):
                rr = np.random.default_rng([11, m, int(al), r])
                Y = lap(irfftn(sq*rfftn(rr.standard_normal((Ms,)*4)), s=(Ms,)*4, axes=(0, 1, 2, 3)), q)[:m, :m, :m, :m]
                I = np.abs(fftn(chi*Y)[idxm]*h**4)**2
                mk = P @ (I/B0t); th = fit_unknown(I)
                fh.write(f"{float(alpha_b**2 - mk[1]/((nu+2)*mk[0])):.17g} {float(alpha_b**2 - th[1]/((th[2]+2)*th[0])):.17g} {float(th[2]):.17g}\n"); fh.flush()
        A = np.loadtxt(fn, ndmin=2)[:reps]; ek, eu, nuh = A[:, 0], A[:, 1], A[:, 2]
        print(f"m={m} alpha^2={al**2:5.1f} | known nu: mean {ek.mean():6.2f} sd {ek.std():6.2f} | unknown nu: mean {eu.mean():6.2f} "
              f"sd {eu.std():6.2f} skew {skew(eu):+.2f} SW p={shapiro(eu).pvalue:.2f} | corr {np.corrcoef(ek,eu)[0,1]:.3f} "
              f"| nu_hat mean {nuh.mean():.4f} sd {nuh.std():.4f} edge {np.mean((nuh<=nus[0]+1e-9)|(nuh>=nus[-1]-1e-9)):.3f} | n={len(A)} | {(time.time()-t0)/max(reps-n0,1):.2f}s/rep", flush=True)
