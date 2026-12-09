"""
Iterated-basis bias correction (d = 4, Matérn nu = 1/2, m = 16): start from alpha_b^2 = 36, then set alpha_b <- alpha_hat and
refit, up to 5 times. Basis variances are precomputed on a grid of alpha_b and interpolated. Same replicates for the one-step and
the iterated estimator.
"""
import numpy as np, sys, time
from numpy.fft import rfftn, irfftn
from scipy.interpolate import CubicSpline
from scipy.stats import skew
from common import Cnu, matern_cov, torus_dist, Localized

d, nu, phi, m, simfac = 4, 0.5, 1.0, int(sys.argv[1]) if len(sys.argv) > 1 else 16, 3
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 300
beta = nu + d/2; L = Localized(m, d, q=1)
abg = np.linspace(2.0, 11.0, 37)
t0 = time.time()
Bg = np.array([[L.Bvar(matern_cov(L.R, nu, a, 1/(a**(2*nu)*Cnu(nu, d)))), L.Bvar(matern_cov(L.R, nu+1, a, 1/(a**(2*nu+2)*Cnu(nu+1, d))))] for a in abg])
spl = [CubicSpline(abg, Bg[:, i, :], axis=0) for i in range(2)]
print(f"m={m} nfreq={len(L.J)} basis grid in {time.time()-t0:.0f}s", flush=True)
def fit(I, ab):
    B0, B1 = spl[0](ab), spl[1](ab); A = np.stack([np.ones(len(B0)), B1/B0], 1)
    mu = np.linalg.lstsq(A, I/B0, rcond=None)[0]; return ab**2 - mu[1]/(beta*mu[0])
Ms = simfac*m; Rs = torus_dist(Ms, 1.0/m, d); ax = tuple(range(d))
for al in (4.0, 8.0):
    sq = np.sqrt(np.clip(rfftn(matern_cov(Rs, nu, al, phi/al**(2*nu)), axes=ax).real, 0, None))
    one, it = [], []
    for r in range(reps):
        rr = np.random.default_rng([77, m, int(al), r])
        Yf = irfftn(sq*rfftn(rr.standard_normal((Ms,)*d), axes=ax), s=(Ms,)*d, axes=ax)
        I = L.coeffs(Yf[(slice(0, 2*m),)*d])
        a2 = fit(I, 6.0); one.append(a2)
        for _ in range(5):
            a2 = fit(I, float(np.clip(np.sqrt(max(a2, 4.0)), abg[0], abg[-1])))
        it.append(a2)
    one, it = np.array(one), np.array(it)
    print(f"m={m} alpha^2={al**2:5.1f} | one-step (alpha_b^2=36): mean {one.mean():6.2f} (se {one.std()/np.sqrt(reps):.2f}) sd {one.std():6.2f} "
          f"| iterated: mean {it.mean():6.2f} (se {it.std()/np.sqrt(reps):.2f}) sd {it.std():6.2f} skew {skew(it):+.2f}", flush=True)
