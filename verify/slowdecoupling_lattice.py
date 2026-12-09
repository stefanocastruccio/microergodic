"""Correlation of the regressors |j|^-2 and log|j| (constant removed) over the d=4 half-lattice band 2 <= |j| <= 0.4 m
used in the simulations, and the implied variance inflation 1/(1-rho^2) (Remarks 5 and S7)."""
import numpy as np
for m in (16, 24, 32):
    R = 0.4 * m; r = np.arange(-int(R), int(R) + 1)
    J = np.stack(np.meshgrid(r, r, r, r, indexing='ij'), -1).reshape(-1, 4)
    n = np.sqrt((J**2).sum(1)); J, n = J[(n >= 2) & (n <= R)], n[(n >= 2) & (n <= R)]
    first = J[np.arange(len(J)), np.argmax(J != 0, axis=1)]
    n = n[first > 0]                                   # half lattice: first nonzero coordinate positive
    x, y = n**-2.0, np.log(n); x, y = x - x.mean(), y - y.mean()
    rho = (x @ y) / np.sqrt((x @ x) * (y @ y))
    print(f"m={m} nfreq={len(n)} rho={rho:.3f} inflation={1/(1-rho**2):.2f}")
