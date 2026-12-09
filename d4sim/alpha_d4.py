"""
Matérn d = 4: Monte Carlo of the localized least-squares jet estimator of alpha^2 (paper, Theorem 5 and Corollary 2).

Truth   : stationary Matérn(nu, alpha) on [0,1)^4, grid m^4 (spacing h = 1/m), microergodic phi = s2 alpha^(2 nu) fixed.
          Simulated by circulant embedding on the (3m)^4 torus (negative eigenvalues reported and set to zero); optional 5th
          argument: torus factor (e.g. 4 for (4m)^4), with replicates stored separately.
Basis   : b0 = (alpha_b^2+|w|^2)^(-beta), b1 = (alpha_b^2+|w|^2)^(-beta-1), beta = nu + 2, i.e. Matérn(nu, alpha_b) and
          Matérn(nu+1, alpha_b) covariances normalized to unit spectral coefficient. Then
            f_true = mu0 b0 + mu1 b1 + O(|w|^(-2 beta - 4)),   mu0 = C phi,  mu1 = -mu0 beta (alpha^2 - alpha_b^2),
          and alpha_hat^2 = alpha_b^2 - mu1_hat / (beta mu0_hat).
Data    : X_j = h^4 sum_t chi(t) e^{-2 pi i j.t} Y(t)  (one FFT), j in the half-lattice ball 2 <= |j| <= 0.4 m (|k| <= 0.8 pi/h).
          chi = smooth plateau taper (C^infinity, edge width eps).
Model   : B_i(j) = Var(X_j) under basis i, computed EXACTLY on the grid (aliasing and discretization included):
          B(j) = h^8 sum_d K(d h) A_chi(d) e^{-2 pi i j.d / m},  A_chi = grid autocorrelation of chi.
Output  : exact mean of alpha_hat^2 (from the exact true variances), MC mean / sd, asymptotic sd (mu0^2 kappa H^-1 + delta
          method), skewness, Shapiro-Wilk test; for two values of alpha with the same phi.
"""
import numpy as np, sys, time, os
from scipy.special import kv, gamma as G
from scipy.stats import skew, kurtosis, shapiro

# Frequency set: half-lattice ball K0 <= |j| <= BALL_C*m/2, i.e. |k| <= c*pi/h with c = BALL_C < 1 (Theorem 5).
# Taper: fixed plateau taper on [TAPER_W, 1-TAPER_W] (independent of m), as the theory assumes a fixed chi.
BALL_C, TAPER_W = 0.8, 0.125
from numpy.fft import rfftn, irfftn, fftn

d = 4
def C(nu): return G(nu + d/2)/(np.pi**(d/2)*G(nu))      # spectral constant, K(h) = int e^{i w h} f(w) dw
def matern_cov(r, nu, alpha, s2):
    x = alpha*r; out = np.full_like(x, s2); m = x > 0
    out[m] = s2*2**(1-nu)/G(nu)*x[m]**nu*kv(nu, x[m]); return out

def torus_dist(M, h):
    i = np.arange(M); i = np.minimum(i, M - i)*h
    g = np.meshgrid(i, i, i, i, indexing='ij', sparse=True)
    return np.sqrt(sum(x**2 for x in g))

def plateau(t, eps):
    def s(x):  # smooth step 0->1 on [0,1]
        x = np.clip(x, 0, 1); a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0)
        b = np.where(x < 1, np.exp(-1/np.maximum(1-x, 1e-300)), 0.0); return a/(a+b)
    return s(t/eps)*s((1-t)/eps)

def lap(F, q):  # q-th power of the 2nd-difference Laplacian on a 4D periodic array (unnormalized, h-free)
    for _ in range(q):
        F = sum(np.roll(F, 1, a) + np.roll(F, -1, a) for a in range(4)) - 8*F
    return F

def run(m, nu, alphas, alpha_b, phi, reps, K0, eps, rng, q=0, simfac=3):
    beta = nu + d/2; h = 1.0/m; M = 2*m; Ms = simfac*m
    Rs = torus_dist(Ms, h)
    t = (np.arange(m) + 0.5)*h
    w = TAPER_W; assert w >= 2*q*h   # taper vanishes on the outer 2q grid points so filtered values only use [0,m)
    c1 = plateau(np.clip((t - w)/(1 - 2*w), 0, 1), eps); chi = c1[:, None, None, None]*c1[None, :, None, None]*c1[None, None, :, None]*c1[None, None, None, :]
    kappa = (chi**4).mean()/((chi**2).mean())**2
    # autocorrelation of chi on the (2m)^4 torus (no wrap-around because of zero padding)
    pad = np.zeros((M,)*4); pad[:m, :m, :m, :m] = chi
    Achi = irfftn(np.abs(rfftn(pad))**2, s=(M,)*4, axes=(0,1,2,3))
    R = torus_dist(M, h)
    def Bvar(K):  # exact Var(X_j) for covariance array K on lag torus (after the prewhitening filter)
        return np.real(fftn(lap(lap(K, q), q)*Achi))*h**8   # index j mod M; we only use |j| <= m/2-1
    # frequency set: half-lattice, K0 <= |j|_2, |j|_inf <= m/2-1
    jr = np.arange(-(m//2-1), m//2)
    J = np.stack(np.meshgrid(jr, jr, jr, jr, indexing='ij'), -1).reshape(-1, 4)
    # lexicographic positivity, vectorized
    lex = np.zeros(len(J), bool); undecided = np.ones(len(J), bool)
    for c in range(4):
        lex |= undecided & (J[:, c] > 0); undecided &= (J[:, c] == 0)
    nrm = np.sqrt((J**2).sum(1)); sel = lex & (nrm >= K0) & (nrm <= BALL_C*m/2); J = J[sel]
    idxM = tuple(((2*J) % M).T); idxm = tuple((J % m).T)   # e^{-2 pi i j d/m} = e^{-2 pi i (2j) d/M}
    B0 = Bvar(matern_cov(R, nu, alpha_b, 1/(alpha_b**(2*nu)*C(nu))))[idxM]
    B1 = Bvar(matern_cov(R, nu+1, alpha_b, 1/(alpha_b**(2*nu+2)*C(nu+1))))[idxM]
    A = np.stack([np.ones(len(J)), B1/B0], 1); H = A.T @ A; Hi = np.linalg.inv(H); P = Hi @ A.T
    out = []
    for al in alphas:
        s2 = phi/al**(2*nu); mu0 = phi*C(nu); mu1 = -mu0*beta*(al**2 - alpha_b**2)
        Kt = matern_cov(R, nu, al, s2)
        lam = rfftn(matern_cov(Rs, nu, al, s2)).real; neg = lam.min()/lam.max(); lam = np.clip(lam, 0, None)
        vt = Bvar(Kt)[idxM]
        mexact = P @ (vt/B0); a2_exact = alpha_b**2 - mexact[1]/(beta*mexact[0])
        Vas = mu0**2*kappa*Hi; g = np.array([mu1/(beta*mu0**2), -1/(beta*mu0)])
        sd_as = np.sqrt(g @ Vas @ g)
        # refined finite-N variance: Var Z_k ~ (v_k/B0_k)^2 instead of mu0^2 (exact true v_k here)
        Vref = kappa*(P*(vt/B0)**2) @ P.T; sd_ref = np.sqrt(g @ Vref @ g)
        sq = np.sqrt(lam)
        # resumable: one line per replicate in reps/known_m{m}_a{al}.txt, replicate r uses its own seed
        os.makedirs('reps', exist_ok=True); fn = f'reps/ball_known_m{m}_a{int(al)}' + ('' if simfac == 3 else f'_sf{simfac}') + '.txt'
        done = np.loadtxt(fn, ndmin=1) if os.path.exists(fn) and os.path.getsize(fn) > 0 else np.zeros(0)
        t0 = time.time(); n0 = len(done)
        with open(fn, 'a') as fh:
            for r in range(n0, reps):
                rr = np.random.default_rng([2026, m, int(al), r])
                Y = lap(irfftn(sq*rfftn(rr.standard_normal((Ms,)*4)), s=(Ms,)*4, axes=(0,1,2,3)), q)[:m, :m, :m, :m]
                X = fftn(chi*Y)*h**4
                Z = np.abs(X[idxm])**2/B0
                mu = P @ Z; fh.write(f"{float(alpha_b**2 - mu[1]/(beta*mu[0])):.17g}\n"); fh.flush()
        e = np.loadtxt(fn, ndmin=1)[:reps]; z = (e - e.mean())/e.std(); reps = len(e)
        out.append(dict(m=m, alpha2=al**2, nfreq=len(J), kappa=kappa, neg_eig=neg, exact_mean=a2_exact,
                        mc_mean=e.mean(), mc_sd=e.std(), se_mean=e.std()/np.sqrt(reps), sd_asym=sd_as,
                        skew=skew(e), exkurt=kurtosis(e), ks_p=shapiro(e).pvalue, sec_per_rep=(time.time()-t0)/max(reps-n0,1)))
        r_ = out[-1]
        print(f"m={m:3d} alpha^2={al**2:6.1f} nfreq={len(J):7d} kappa={kappa:.3f} min-eig={neg:+.1e} | exact E[a2^]={a2_exact:7.2f} "
              f"| MC mean {r_['mc_mean']:7.2f} (se {r_['se_mean']:.2f}) sd {r_['mc_sd']:6.2f} asym sd {sd_as:6.2f} ref sd {sd_ref:6.2f} "
              f"| skew {r_['skew']:+.2f} exkurt {r_['exkurt']:+.2f} SW p={r_['ks_p']:.2f} | {r_['sec_per_rep']:.2f}s/rep", flush=True)
    return out

if __name__ == '__main__':
    ms = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [12, 16, 24, 32]
    reps = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = np.random.default_rng(2026)
    nu, alpha_b, phi, K0, eps = 0.5, 6.0, 1.0, 2.0, 0.2
    q = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    print(f"nu={nu} beta={nu+2} alpha_b={alpha_b} phi={phi} K0={K0} taper eps={eps} prewhitening Laplacian^{q}; alphas 4 and 8 (same phi)")
    res = []
    for m in ms:
        alphas = [float(a) for a in sys.argv[4].split(',')] if len(sys.argv) > 4 else [4.0, 8.0]
        simfac = int(sys.argv[5]) if len(sys.argv) > 5 else 3
        res += run(m, nu, alphas, alpha_b, phi, reps, K0, eps, rng, q, simfac)
    np.save(f'alpha_d4_results_q{q}.npy', res, allow_pickle=True)
