"""M3/M4 checks for the Nevanlinna (bounded-type) route.

Lambda(t) := (1 - e^{-2 pi t}) * F(t),  F(t) = t s(t) = sum_n a_n t/(t^2+n^2).
Claims checked numerically:
 (1) Lambda is entire with Lambda(ik) = pi * a_|k|           (poles of F cancelled)
 (2) |Lambda(t)| <= B(|t|) := 5.82*(12 + 2 log(2|t|+2)) for Re t >= 0   (growth lemma)
 (3) sum_{t_k >= tau} 1/t_k <= (2/tau) * (4.42 + log(1+tau)/6 + log(1/|Lambda(tau)|))   (Blaschke bound)
"""
import numpy as np
from m1_baseline import sequences, s_on_grid

N = 2**15


def F_complex(a, t, chunk=64):
    n2 = np.arange(1, len(a) + 1, dtype=np.float64) ** 2
    out = np.empty(len(t), dtype=np.complex128)
    for i in range(0, len(t), chunk):
        tt = t[i:i + chunk, None]
        out[i:i + chunk] = (a * tt / (tt * tt + n2)).sum(axis=1)
    return out


def Lam(a, t):
    return (1 - np.exp(-2 * np.pi * t)) * F_complex(a, t)


def B(r):
    return 5.82 * (12 + 2 * np.log(2 * r + 2))


def main():
    rng = np.random.default_rng(3)
    seqs = {k: v[:N] for k, v in sequences(2**17, np.random.default_rng(20261128)).items()
            if k in ("random (seed A)", "Thue-Morse", "Liouville lambda(n)", "sign cos(3 log n)")}
    seqs["all ones"] = np.ones(N)
    seqs["alternating"] = np.array([(-1.0) ** n for n in range(1, N + 1)])
    y0 = 100.5
    seqs["aligned to max |F(i*100.5)|"] = np.sign(np.arange(1, N + 1) ** 2 - y0 ** 2).astype(float)

    # (1) values at the cancelled poles
    print("(1) Lambda(ik) vs pi*a_k, k = 1..40 (evaluated at ik + 1e-7)")
    k = np.arange(1, 41)
    worst1 = 0.0
    for name, a in seqs.items():
        err = np.abs(Lam(a, 1j * k + 1e-7) - np.pi * a[k - 1]).max()
        worst1 = max(worst1, err)
    print(f"    max |Lambda(ik) - pi a_k| over all sequences: {worst1:.2e}")

    # (2) growth lemma on the closed right half-plane, including near the imaginary axis
    ys = np.arange(-150, 150, 0.11) + 0.013
    xs = np.array([0.0, 0.03, 0.2, 1.0, 3.0, 10.0, 30.0])
    grid = (xs[:, None] + 1j * ys[None, :]).ravel()
    poles = np.arange(-150, 151)
    poles = poles[poles != 0]
    near = np.concatenate([1j * poles + d for d in (0.05, 0.25, 0.25j + 0.0, -0.25j, 0.1 + 0.1j, 0.01 - 0.2j)])
    pts = np.concatenate([grid, near])
    print(f"\n(2) growth ratio |Lambda(t)|/B(|t|) on {len(pts)} points with Re t >= 0, |Im t| <= 150")
    worst2 = 0.0
    for name, a in seqs.items():
        r = np.abs(Lam(a, pts)) / B(np.abs(pts))
        worst2 = max(worst2, r.max())
        print(f"    {name:30s} max ratio = {r.max():.3f}   (max |Lambda| = {np.abs(Lam(a, pts)).max():6.2f})")
    print(f"    => worst ratio {worst2:.3f} ({'PASS' if worst2 <= 1 else 'FAIL'})")

    # (3) Blaschke bound with tau = 10, using zeros found on [10, 300]
    print("\n(3) Blaschke bound at tau = 10 (zeros located on [10, 300])")
    tau = 10.0
    t = np.arange(tau, 300, 0.01)
    for name, a in seqs.items():
        s = s_on_grid(a, t)
        z = t[np.flatnonzero(np.signbit(s[1:]) != np.signbit(s[:-1]))]
        lhs = float((1 / z).sum()) if len(z) else 0.0
        lam_tau = abs(Lam(a, np.array([tau + 0j]))[0])
        rhs = (2 / tau) * (4.42 + np.log(1 + tau) / 6 + np.log(1 / lam_tau))
        print(f"    {name:30s} zeros found: {len(z):2d}  sum 1/t_k = {lhs:.4f}  <=  bound {rhs:.3f}  "
              f"{'ok' if lhs <= rhs else 'VIOLATION'}")


if __name__ == "__main__":
    main()
