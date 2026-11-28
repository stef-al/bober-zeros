import numpy as np
from m1_baseline import sequences, s_on_grid
from m3_checks import Lam, N
A = np.log(72) + np.log(3*np.sqrt(2))/6
tau = 10.0
seqs = {k: v[:N] for k, v in sequences(2**17, np.random.default_rng(20261128)).items()
        if k in ("random (seed A)", "Thue-Morse", "Liouville lambda(n)", "sign cos(3 log n)")}
seqs["all ones"] = np.ones(N)
seqs["alternating"] = np.array([(-1.0)**n for n in range(1, N+1)])
seqs["aligned (max |F(100.5 i)|)"] = np.sign(np.arange(1, N+1)**2 - 100.5**2).astype(float)
t = np.arange(tau, 300, 0.01)
print(f"A = {A:.4f}")
for name, a in seqs.items():
    s = s_on_grid(a, t)
    z = t[np.flatnonzero(np.signbit(s[1:]) != np.signbit(s[:-1]))]
    lhs = float((1/z).sum()) if len(z) else 0.0
    lam = abs(Lam(a, np.array([tau+0j]))[0])
    rhs = (A + np.log(1+tau)/6 + np.log(1/lam))/tau
    print(f"{name:28s} zeros={len(z)} sum={lhs:.4f} bound={rhs:.3f} ok={lhs<=rhs}")
