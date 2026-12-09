"""
Finite-N theory for Matérn d=4 with unknown smoothness: predicted sd of alpha_hat^2 with nu known vs unknown,
from the exact grid regressors (a0, a1) and (a0, a1, l), l = (mu0 dB0/dnu + mu1 dB1/dnu)/B0, via mu0^2 kappa H^-1 and the
delta method. Also the continuum (lattice-sum) version for large N, showing how slowly the boundary coordinate decouples.
"""
import numpy as np, sys
from alpha_d4 import C
import alpha_d4_unknown_nu as U   # builds the grid basis for m from argv
nu, ab, phi = 0.5, 6.0, 1.0; beta = nu + 2
for al in [4.0, 8.0]:
    mu0 = phi*C(nu); mu1 = -mu0*beta*(al**2 - ab**2)
    B0, B1 = U.B(nu); e0, e1 = U.dB(nu)
    a = np.stack([np.ones(len(B0)), B1/B0], 1); l = (mu0*e0 + mu1*e1)/B0
    kap = (U.chi**4).mean()/((U.chi**2).mean())**2
    for lab, X in [("known", a), ("unknown", np.column_stack([a, l]))]:
        V = mu0**2*kap*np.linalg.inv(X.T @ X)
        g = np.zeros(X.shape[1]); g[0] = mu1/(beta*mu0**2); g[1] = -1/(beta*mu0)
        if X.shape[1] == 3: g[2] = mu1/(beta**2*mu0)
        print(f"m={U.m} alpha^2={al**2:5.1f} {lab:8s}: predicted sd(alpha^2) = {np.sqrt(g @ V @ g):7.2f}")
# continuum lattice sums (half lattice, k = 2 pi j): normalized correlation between the boundary regressor |k|^-2 and log|k|,
# after projecting out the constant, as N grows
print("\nN (=2 pi jmax)  corr(|k|^-2, log|k| | const)  variance inflation of mu1 = 1/(1-corr^2)")
for jmax in [8, 16, 32, 64, 128, 1024, 10**4, 10**6]:
    r = np.geomspace(2, jmax, 4000); wgt = r**3*np.gradient(r)      # radial measure in 4D up to constants
    x = r**-2.0; y = np.log(r); one = np.ones_like(r)
    def proj(u):  # remove constant
        return u - (u*wgt).sum()/wgt.sum()
    xc, yc = proj(x), proj(y)
    c = (xc*yc*wgt).sum()/np.sqrt((xc*xc*wgt).sum()*(yc*yc*wgt).sum())
    print(f"{2*np.pi*jmax:12.0f}   {c:+.3f}   {1/(1-c*c):.2f}")
