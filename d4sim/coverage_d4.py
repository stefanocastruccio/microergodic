"""
Coverage of Wald intervals for alpha^2 (d = 4, nu known) built from the plug-in sandwich of Remark 2.

For each stored replicate alpha_hat^2 (reps/ball_known_m{m}_a{al}.txt, produced by alpha_d4.py with q = 1) we compute the
plug-in standard deviation
    sd_hat = (1/beta) * sqrt( kappa * u^T P diag(w_hat^2) P^T u ),   w_hat_k = 1 - beta (alpha_hat^2 - alpha_b^2) a_1(k),  u = (r_hat, -1),
with r_hat = mu1_hat/mu0_hat = -beta (alpha_hat^2 - alpha_b^2). This is the sandwich of Remark 2 with the delta method for
alpha^2 = alpha_b^2 - mu1/(beta mu0); mu0_hat cancels exactly, so sd_hat is a function of alpha_hat^2 alone (no oracle input).
Reports the mean of sd_hat against the Monte Carlo sd, and the coverage of alpha_hat^2 +- z sd_hat for nominal 90% and 95%.
Same design as alpha_d4.py (ball |k| <= 0.8 pi/h, fixed taper, one Laplacian prewhitening step, exact grid basis variances).
"""
import numpy as np, sys
from numpy.fft import rfftn, irfftn, fftn
import alpha_d4 as A

def basis(m, nu=0.5, alpha_b=6.0, K0=2.0, eps=0.2, q=1):
    d = 4; h = 1.0/m; M = 2*m
    t = (np.arange(m) + 0.5)*h; w = A.TAPER_W
    c1 = A.plateau(np.clip((t - w)/(1 - 2*w), 0, 1), eps)
    chi = c1[:, None, None, None]*c1[None, :, None, None]*c1[None, None, :, None]*c1[None, None, None, :]
    kappa = (chi**4).mean()/((chi**2).mean())**2
    pad = np.zeros((M,)*4); pad[:m, :m, :m, :m] = chi
    Achi = irfftn(np.abs(rfftn(pad))**2, s=(M,)*4, axes=(0, 1, 2, 3))
    R = A.torus_dist(M, h)
    Bvar = lambda K: np.real(fftn(A.lap(A.lap(K, q), q)*Achi))*h**8
    jr = np.arange(-(m//2 - 1), m//2)
    J = np.stack(np.meshgrid(jr, jr, jr, jr, indexing='ij'), -1).reshape(-1, 4)
    lex = np.zeros(len(J), bool); und = np.ones(len(J), bool)
    for c in range(4):
        lex |= und & (J[:, c] > 0); und &= (J[:, c] == 0)
    nrm = np.sqrt((J**2).sum(1)); J = J[lex & (nrm >= K0) & (nrm <= A.BALL_C*m/2)]
    idx = tuple(((2*J) % M).T)
    B0 = Bvar(A.matern_cov(R, nu, alpha_b, 1/(alpha_b**(2*nu)*A.C(nu))))[idx]
    B1 = Bvar(A.matern_cov(R, nu + 1, alpha_b, 1/(alpha_b**(2*nu + 2)*A.C(nu + 1))))[idx]
    a1 = B1/B0; Amat = np.stack([np.ones(len(J)), a1], 1); P = np.linalg.solve(Amat.T @ Amat, Amat.T)
    return kappa, a1, P

if __name__ == '__main__':
    nu, alpha_b = 0.5, 6.0; beta = nu + 2
    for m in [int(x) for x in sys.argv[1].split(',')]:
        kappa, a1, P = basis(m)
        for al in (4, 8):
            e = np.loadtxt(f'reps/ball_known_m{m}_a{al}.txt', ndmin=1)
            sdh = np.empty(len(e))
            for i, a2 in enumerate(e):
                r = -beta*(a2 - alpha_b**2); w2 = (1 + r*a1)**2
                u = np.array([r, -1.0]); Pu = u @ P
                sdh[i] = np.sqrt(kappa*np.sum(Pu**2*w2))/beta
            cov = {z: np.mean(np.abs(e - al**2) <= z*sdh) for z in (1.645, 1.96)}
            print(f"m={m:3d} alpha^2={al**2:5.1f} n={len(e)} | MC sd {e.std():6.2f}  mean plug-in sd {sdh.mean():6.2f} "
                  f"(median {np.median(sdh):6.2f}) | coverage 90%: {cov[1.645]:.3f}  95%: {cov[1.96]:.3f}", flush=True)
