"""
Exact KL tests of the spectral-jet dichotomy (paper, Theorem 1).
KL(P1||P2) on n-point regular grids of [0,1]^d as n grows. Prediction: if the first differing jet
coefficient has relative order gamma, KL ~ n^{(d-2 gamma)/d} for gamma<d/2, ~ log n at gamma=d/2,
bounded for gamma>d/2.
 (a) d=1: P1 = Matern(nu1=0.5, alpha), P2 = s2*[(1-w) Matern(0.5,alpha) + w Matern(nu2,alpha)],
     s2=1/(1-w) so the leading coefficient matches; first mismatch at gamma = 2(nu2-nu1).
 (b) d=2: generalized Cauchy, s2*a^-delta matched; first mismatch at gamma = delta.
"""
import numpy as np, sys
from scipy.linalg import cho_factor, cho_solve
from scipy.special import kv, gamma as G
from scipy.spatial.distance import pdist, squareform

def matern(D, nu, alpha):
    x = alpha*D; out = np.ones_like(x)
    m = x > 0
    out[m] = 2**(1-nu)/G(nu) * x[m]**nu * kv(nu, x[m])
    return out
def kl(S1, S2):
    n = len(S1); c = cho_factor(S2); M = cho_solve(c, S1)
    ld1 = 2*np.log(np.diag(np.linalg.cholesky(S1))).sum(); ld2 = 2*np.log(np.diag(c[0])).sum()
    return 0.5*(np.trace(M) - n - (ld1 - ld2))
def report(label, ns, v, pred):
    v = np.array(v); ns = np.array(ns, float)
    loc = np.diff(np.log(np.maximum(v - v[0]*0, 1e-12)))/np.diff(np.log(ns))
    print(f"{label}: KL " + " ".join(f"{x:.4f}" for x in v))
    print(f"   increments {' '.join(f'{x:.4f}' for x in np.diff(v))} | local log-log slope {' '.join(f'{x:.2f}' for x in loc)} | prediction: {pred}")

which = (sys.argv[1] if len(sys.argv) > 1 else 'ab') if __name__ == '__main__' else ''
if 'a' in which:
    print("(a) d=1 Matern mixture, nu1=0.5, w=0.3, alpha=2")
    ns = [100, 200, 400, 800, 1600, 3200]
    for nu2 in [0.6, 0.75, 1.0]:
        gam = 2*(nu2-0.5); v = []
        for n in ns:
            x = np.linspace(0, 1, n); D = np.abs(x[:, None]-x[None, :])
            M1 = matern(D, 0.5, 2.0); w = 0.3
            S2 = (1/(1-w))*((1-w)*M1 + w*matern(D, nu2, 2.0))
            v.append(kl(M1, S2))
        pred = (f"slope -> {(1-2*gam):.2f}" if gam < 0.5 else ("log n (constant increments)" if gam == 0.5 else "bounded"))
        report(f" nu2={nu2} (gamma={gam:.2f})", ns, v, pred)
if 'b' in which:
    print("(b) d=2 generalized Cauchy, beta=1, a1=0.5, a2=1, s2*a^-delta matched")
    ms = [10, 14, 20, 28, 40, 56]
    for de in [0.6, 1.0, 1.4]:
        v = []
        for m in ms:
            g = np.linspace(0, 1, m); X = np.stack(np.meshgrid(g, g, indexing='ij'), -1).reshape(-1, 2)
            D = squareform(pdist(X))
            S1 = (1+(D/0.5)**de)**(-1/de); S2 = 2**de*(1+(D/1.0)**de)**(-1/de)
            v.append(kl(S1, S2))
        pred = (f"slope -> {(2-2*de)/2:.2f}" if de < 1 else ("bounded (degenerate case: the j=2 term |h|^2 is smooth)" if de == 1 else "bounded"))
        report(f" delta={de}", [m*m for m in ms], v, pred)
