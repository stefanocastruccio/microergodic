# Exact KL between two generalized Cauchy models K(h)=s2*(1+(|h|/a)^delta)^(-beta/delta)
# on a regular grid in [0,1] (d=1), with the leading microergodic coefficient s2*a^-delta matched.
# Jet prediction: 2nd coefficient (relative order gamma=delta) is microergodic iff delta <= d/2,
# so KL should diverge (~ n^(1-2delta), or log n at delta=1/2) for delta<=1/2 and stay bounded for delta>1/2.
import numpy as np
from scipy.linalg import cho_factor, cho_solve
def K(D, s2, a, de, be): return s2*(1+(D/a)**de)**(-be/de)
def kl(n, de, be=1.0, a1=0.5, a2=1.0):
    x = np.linspace(0,1,n); D = np.abs(x[:,None]-x[None,:])
    s2_1 = 1.0; s2_2 = s2_1*(a2/a1)**de
    S1, S2 = K(D,s2_1,a1,de,be), K(D,s2_2,a2,de,be)
    c = cho_factor(S2); M = cho_solve(c,S1)
    ld1 = 2*np.log(np.diag(np.linalg.cholesky(S1))).sum(); ld2 = 2*np.log(np.diag(c[0])).sum()
    return 0.5*(np.trace(M)-n-(ld1-ld2))
ns = [100,200,400,800,1600,3200]
for de in [0.3,0.5,0.8,1.2]:
    v = [kl(n,de) for n in ns]
    print(f"delta={de}: " + " ".join(f"{k:.3f}" for k in v), "| increments:", " ".join(f"{d:.3f}" for d in np.diff(v)))
