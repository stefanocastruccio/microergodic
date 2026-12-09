"""
Comparison 2 (d = 5, Matérn nu = 1/2): estimating alpha^2 (microergodic for d >= 5; jet order gamma_1 = 2 < d/2).
  ours : localized least-squares jet estimator (Theorem 5(a)), basis Matérn(nu, alpha_b), Matérn(nu+1, alpha_b); rate N^{-(d/2-2)}.
  QV   : Anderes-type quadratic-variation estimator with two increment orders at one scale h: QV_q = mean of (L^q Y)^2 over
         interior points, L the discrete Laplacian, q = 2, 3. Its expectation is linear in the same jet coordinates,
         E QV_q = mu0 e_{q0} + mu1 e_{q1} + remainder, with e_{qj} computed exactly on the grid from the basis covariances;
         solving the 2x2 system gives (mu0, mu1) and alpha_hat^2 = alpha_b^2 - mu1/(beta mu0).
Exact simulation by circulant embedding on the (simfac*m)^5 torus. Resumable: one line per replicate in reps/.
"""
import numpy as np, sys, time, os
from numpy.fft import rfftn, irfftn
from scipy.stats import skew
from common import Cnu, matern_cov, torus_dist, lap, Localized

d, nu, alb, phi, simfac = 5, 0.5, 6.0, 1.0, 2
beta = nu + d/2
m = int(sys.argv[1]); reps = int(sys.argv[2]); alphas = [float(a) for a in sys.argv[3].split(',')] if len(sys.argv) > 3 else [4.0, 8.0]
L = Localized(m, d, q=1)
K0 = matern_cov(L.R, nu, alb, 1/(alb**(2*nu)*Cnu(nu, d))); K1 = matern_cov(L.R, nu+1, alb, 1/(alb**(2*nu+2)*Cnu(nu+1, d)))
B0, B1 = L.Bvar(K0), L.Bvar(K1)
A = np.stack([np.ones(len(B0)), B1/B0], 1); P = np.linalg.solve(A.T @ A, A.T)
qs = (2, 3)
E = np.array([[lap(lap(K, q, d), q, d).flat[0] for K in (K0, K1)] for q in qs])   # E QV_q = sum_j mu_j E[q, j]
print(f"QV system: condition number {np.linalg.cond(E / E[:, :1]):.2e} after scaling rows by e_q0", flush=True)
Ms = simfac*m; Rs = torus_dist(Ms, 1.0/m, d); ax = tuple(range(d))
os.makedirs('reps', exist_ok=True)
for al in alphas:
    s2 = phi/al**(2*nu); lam = rfftn(matern_cov(Rs, nu, al, s2), axes=ax).real
    neg = lam.min()/lam.max(); sq = np.sqrt(np.clip(lam, 0, None))
    fn = f'reps/ball_d5_m{m}_a{int(al)}.txt'; n0 = len(np.loadtxt(fn, ndmin=2)) if os.path.exists(fn) and os.path.getsize(fn) > 0 else 0
    t0 = time.time()
    with open(fn, 'a') as fh:
        for r in range(n0, reps):
            rr = np.random.default_rng([5, m, int(al), r])
            Yf = irfftn(sq*rfftn(rr.standard_normal((Ms,)*d), axes=ax), s=(Ms,)*d, axes=ax)
            mu = P @ (L.coeffs(Yf[(slice(0, 2*m),)*d] if Ms >= 2*m else Yf)/B0)
            a_ours = alb**2 - mu[1]/(beta*mu[0])
            Q = []
            for q in qs:
                Z = lap(Yf, q, d)[(slice(q, m - q),)*d]       # interior points: stencils stay inside the window
                Q.append(np.mean(Z**2))
            muq = np.linalg.solve(E, np.array(Q)); a_qv = alb**2 - muq[1]/(beta*muq[0])
            fh.write(f"{float(a_ours):.17g} {float(a_qv):.17g}\n"); fh.flush()
    R_ = np.loadtxt(fn, ndmin=2)[:reps]
    print(f"d=5 m={m} alpha^2={al**2:5.1f} n={m**d} nfreq={len(B0)} min-eig={neg:+.1e} | ours: mean {R_[:,0].mean():7.2f} sd {R_[:,0].std():7.2f} "
          f"skew {skew(R_[:,0]):+.2f} | QV(q=2,3): mean {R_[:,1].mean():7.2f} sd {R_[:,1].std():7.2f} skew {skew(R_[:,1]):+.2f} "
          f"| sd ratio ours/QV {R_[:,0].std()/R_[:,1].std():.2f} | n={len(R_)} | {(time.time()-t0)/max(reps-n0,1):.2f}s/rep", flush=True)
