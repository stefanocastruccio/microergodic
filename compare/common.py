"""Dimension-generic helpers for the comparison studies (same construction as d4sim/alpha_d4.py, for any d)."""
import numpy as np
from scipy.special import kv, gamma as G
from numpy.fft import rfftn, irfftn, fftn

def Cnu(nu, d): return G(nu + d/2)/(np.pi**(d/2)*G(nu))     # K(h) = int e^{i w h} f(w) dw
def matern_cov(r, nu, alpha, s2):
    x = alpha*r; out = np.full_like(x, s2, dtype=float); m = x > 0
    out[m] = s2*2**(1-nu)/G(nu)*x[m]**nu*kv(nu, x[m]); return out
def torus_dist(M, h, d):
    i = np.arange(M); i = np.minimum(i, M - i)*h
    g = np.meshgrid(*([i]*d), indexing='ij', sparse=True)
    return np.sqrt(sum(x**2 for x in g))
def plateau(t, eps):
    def s(x):
        x = np.clip(x, 0, 1); a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0)
        b = np.where(x < 1, np.exp(-1/np.maximum(1-x, 1e-300)), 0.0); return a/(a+b)
    return s(t/eps)*s((1-t)/eps)
def lap(F, q, d):
    for _ in range(q):
        F = sum(np.roll(F, 1, a) + np.roll(F, -1, a) for a in range(d)) - 2*d*F
    return F

class Localized:
    """Localized Fourier coefficients on an m^d grid of [0,1)^d with plateau taper and q-fold Laplacian prewhitening."""
    def __init__(self, m, d, q=1, eps=0.2, K0=2.0, ball_c=0.8):
        self.m, self.d, self.q, self.h, self.M = m, d, q, 1.0/m, 2*m
        h, M = self.h, self.M
        t = (np.arange(m) + 0.5)*h; w = max(0.125, 2*q*h)   # fixed taper (independent of m) whenever 2qh <= 1/8
        c1 = plateau(np.clip((t - w)/(1 - 2*w), 0, 1), eps)
        chi = c1
        for _ in range(d - 1): chi = np.multiply.outer(chi, c1)
        self.chi = chi; self.kappa = (chi**4).mean()/((chi**2).mean())**2
        pad = np.zeros((M,)*d); pad[(slice(0, m),)*d] = chi
        ax = tuple(range(d))
        self.Achi = irfftn(np.abs(rfftn(pad, axes=ax))**2, s=(M,)*d, axes=ax)
        self.R = torus_dist(M, h, d)
        jr = np.arange(-(m//2 - 1), m//2)
        J = np.stack(np.meshgrid(*([jr]*d), indexing='ij'), -1).reshape(-1, d)
        lex = np.zeros(len(J), bool); und = np.ones(len(J), bool)
        for c in range(d): lex |= und & (J[:, c] > 0); und &= (J[:, c] == 0)
        nr = np.sqrt((J**2).sum(1)); J = J[lex & (nr >= K0) & (nr <= ball_c*m/2)]   # ball |k| <= c pi/h (Theorem 5)
        self.J = J; self.idxM = tuple(((2*J) % M).T); self.idxm = tuple((J % m).T)
    def Bvar(self, K):
        return np.real(fftn(lap(lap(K, self.q, self.d), self.q, self.d)*self.Achi))[self.idxM]*self.h**(2*self.d)
    def coeffs(self, Yfull):
        """Yfull: field on a periodic array whose first m^d block is the observation window."""
        Y = lap(Yfull, self.q, self.d)[(slice(0, self.m),)*self.d]
        return np.abs(fftn(self.chi*Y)[self.idxm]*self.h**self.d)**2
