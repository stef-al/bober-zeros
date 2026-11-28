"""M3/M4 checks for the Nevanlinna (bounded-type) route.

Lambda(t) := (1 - e^{-2 pi t}) * F(t),  F(t) = t s(t) = sum_n a_n t/(t^2+n^2).
Claims checked numerically:
 (1) Lambda is entire with Lambda(ik) = pi * a_|k|           (poles of F cancelled)
 (2) |Lambda(t)| <= 6*(12 + 2 log(2|t|+3)) for Re t >= 0.
 (3) sum_{t_k > tau} 1/t_k <= (A + log(1+tau)/6 - log|Lambda(tau)|)/tau,
     where A = log(72) + log(3 sqrt(2))/6. The grid checks a partial sum for finite sequences.
"""
import numpy as np
from m1_baseline import sequences, s_on_grid, sign_change_brackets

N = 2**15
A = np.log(72) + np.log(3 * np.sqrt(2)) / 6


def F_complex(a, t, chunk=64):
    t = np.asarray(t, dtype=np.complex128)
    return t * s_on_grid(a, t, chunk)


def Lam(a, t):
    """Evaluate the entire extension of the finite sum, including both signs of each pole."""
    a = np.asarray(a)
    t = np.asarray(t, dtype=np.complex128)
    k = np.rint(t.imag)
    d = t - 1j * k
    factor = -np.expm1(-2 * np.pi * d)  # exp(-2 pi i k) = 1
    near = (np.abs(k) >= 1) & (np.abs(k) <= len(a)) & (np.abs(d) <= 0.25)
    out = np.empty_like(t)
    out[~near] = factor[~near] * F_complex(a, t[~near])
    n2 = np.arange(1, len(a) + 1, dtype=np.float64) ** 2
    for i in np.flatnonzero(near):
        z = t[i]
        j = int(abs(k[i])) - 1
        den = z * z + n2
        den[j] = np.inf  # omit the singular term before division
        rest = z * np.sum(a / den)
        slope = factor[i] / d[i] if d[i] != 0 else 2 * np.pi
        out[i] = factor[i] * rest + a[j] * (z / (z + 1j * k[i])) * slope
    return out


def B(r):
    return 6 * (12 + 2 * np.log(2 * r + 3))


def blaschke_bound(tau, lam_abs):
    if not (np.isfinite(tau) and tau > 0 and np.isfinite(lam_abs) and lam_abs > 0):
        raise ValueError("the bound requires positive finite tau and |Lambda(tau)|")
    return (A + np.log1p(tau) / 6 - np.log(lam_abs)) / tau


def check_sequences():
    seqs = {k: v[:N] for k, v in sequences(2**17, np.random.default_rng(20261128)).items()
            if k in ("random (seed A)", "Thue-Morse", "Liouville lambda(n)", "sign cos(3 log n)")}
    seqs["all ones"] = np.ones(N)
    seqs["alternating"] = np.array([(-1.0) ** n for n in range(1, N + 1)])
    y0 = 100.5
    seqs["aligned to max |F(i*100.5)|"] = np.sign(np.arange(1, N + 1) ** 2 - y0 ** 2).astype(float)
    return seqs


def check_blaschke(seqs):
    tau = 10.0
    t = np.linspace(tau, 300, 29001)
    print(f"Blaschke bound at tau = {tau:g}, sign changes on [{tau:g}, 300]")
    for name, a in seqs.items():
        _, right = sign_change_brackets(t, s_on_grid(a, t))
        # Each open bracket contains a zero x with 1/right <= 1/x.
        lhs = np.sum(1 / right)
        rhs = blaschke_bound(tau, abs(Lam(a, [tau])[0]))
        print(f"    {name:30s} brackets: {len(right):2d}  lower sum: {lhs:.4f}  bound: {rhs:.3f}")
        if not lhs <= rhs:
            raise AssertionError(f"{name}: reciprocal-zero lower sum {lhs} exceeds {rhs}")


def main():
    seqs = check_sequences()

    # (1) values at the cancelled poles
    print("(1) Lambda(ik) vs pi*a_|k|, 1 <= |k| <= 40, at the pole and at offset 1e-7")
    k = np.r_[np.arange(-40, 0), np.arange(1, 41)]
    worst1 = 0.0
    for name, a in seqs.items():
        target = np.pi * a[np.abs(k) - 1]
        np.testing.assert_allclose(Lam(a, 1j * k), target, rtol=1e-14, atol=0)
        err = np.abs(Lam(a, 1j * k + 1e-7) - target).max()
        if not err < 1e-5:
            raise AssertionError(f"{name}: pole-offset error {err}")
        worst1 = max(worst1, err)
    print(f"    max error at offset 1e-7: {worst1:.2e}")

    # (2) growth lemma on the closed right half-plane, including near the imaginary axis
    ys = np.arange(-150, 150, 0.11) + 0.013
    xs = np.array([0.0, 0.03, 0.2, 1.0, 3.0, 10.0, 30.0])
    grid = (xs[:, None] + 1j * ys[None, :]).ravel()
    poles = np.arange(-150, 151)
    poles = poles[poles != 0]
    near = np.concatenate([1j * poles + d for d in (0.05, 0.25, 0.25j + 0.0, -0.25j, 0.1 + 0.1j, 0.01 - 0.2j)])
    pts = np.concatenate([grid, near])
    print(f"\n(2) growth ratio |Lambda(t)|/B(|t|) on {len(pts)} right-half-plane samples")
    worst2 = 0.0
    for name, a in seqs.items():
        magnitude = np.abs(Lam(a, pts))
        r = magnitude / B(np.abs(pts))
        if not np.all(r <= 1):
            raise AssertionError(f"{name}: non-finite value or growth-bound violation")
        worst2 = max(worst2, r.max())
        print(f"    {name:30s} max ratio = {r.max():.3f}   (max |Lambda| = {magnitude.max():6.2f})")
    print(f"    => worst ratio {worst2:.3f} ({'PASS' if worst2 <= 1 else 'FAIL'})")

    check_blaschke(seqs)


if __name__ == "__main__":
    main()
