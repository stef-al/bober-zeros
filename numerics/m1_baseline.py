"""M1(a): zero counts of s(t) = sum_{n>=1} a_n/(t^2+n^2) for natural +-1 sequences.

Sign changes on a uniform grid in [0.5, X] bracket zeros of the finite sum.
The grid can miss zeros, and truncation can change the signs of the infinite series.
"""
import time
import numpy as np

N = 2**17
X = 300.0
STEP = 0.02


def liouville(N):
    omega = np.zeros(N + 1, dtype=np.int64)
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, N + 1):
        if not sieve[p]:
            continue
        sieve[p * p::p] = False
        pk = p
        while pk <= N:
            omega[pk::pk] += 1
            pk *= p
    return np.where(omega[1:] % 2 == 0, 1.0, -1.0)


def sequences(N, rng):
    n = np.arange(1, N + 1)
    out = {}
    out["random (seed A)"] = rng.choice([-1.0, 1.0], size=N)
    out["random (seed B)"] = rng.choice([-1.0, 1.0], size=N)
    pc = np.array([bin(k).count("1") for k in n])
    out["Thue-Morse"] = np.where(pc % 2 == 0, 1.0, -1.0)
    rs = np.array([bin(k & (k >> 1)).count("1") for k in n])
    out["Rudin-Shapiro"] = np.where(rs % 2 == 0, 1.0, -1.0)
    out["Liouville lambda(n)"] = liouville(N)
    out["period 4 (++--)"] = np.array([1.0, 1.0, -1.0, -1.0])[(n - 1) % 4]
    out["sign cos(3 log n)"] = np.where(np.cos(3 * np.log(n)) >= 0, 1.0, -1.0)
    out["sign cos(10 log n)"] = np.where(np.cos(10 * np.log(n)) >= 0, 1.0, -1.0)
    return out


def s_on_grid(a, t, chunk=32):
    a = np.asarray(a)
    t = np.asarray(t)
    t = t.astype(np.result_type(t.dtype, np.float64), copy=False)
    n2 = np.arange(1, len(a) + 1, dtype=np.float64) ** 2
    out = np.empty(t.shape, dtype=np.result_type(a, t))
    for i in range(0, len(t), chunk):
        tt = t[i:i + chunk, None]
        out[i:i + chunk] = (a / (tt * tt + n2)).sum(axis=1)
    return out


def sign_change_brackets(t, values):
    """Disjoint sign-change intervals on an increasing real grid, skipping sampled zeros."""
    t, values = np.asarray(t), np.asarray(values)
    if t.ndim != 1 or t.shape != values.shape:
        raise ValueError("expected a one-dimensional grid with one series value per point")
    if not np.isfinite(t).all() or not np.all(t[1:] > t[:-1]):
        raise ValueError("grid points must be finite and strictly increasing")
    if not np.isfinite(values).all():
        raise ValueError("non-finite series value on the zero-search grid")
    nonzero = np.flatnonzero(values)
    signs = np.signbit(values[nonzero])
    changes = signs[:-1] != signs[1:]
    return t[nonzero[:-1][changes]], t[nonzero[1:][changes]]


def main():
    rng = np.random.default_rng(20261128)
    t = np.arange(0.5, X + STEP / 2, STEP)
    print(f"grid: {len(t)} points in [0.5, {X}], step {STEP}; N = {N}")
    for name, a in sequences(N, rng).items():
        t0 = time.time()
        s = s_on_grid(a, t)
        left, right = sign_change_brackets(t, s)
        zeros = (left + right) / 2
        by_window = [int(((zeros >= lo) & (zeros < 2 * lo)).sum()) for lo in (1, 2, 4, 8, 16, 32, 64, 128)]
        tail = float(np.abs(s[-50:]).mean())
        print(f"{name:22s} sign changes in [0.5,{int(X)}]: {len(zeros):3d}   per dyadic window [T,2T), T=1..128: {by_window}"
              f"   |s| near t={int(X)}: {tail:.2e}   ({time.time()-t0:.0f}s)")
        if 0 < len(zeros) <= 12:
            print(" " * 24 + "zeros at t ~ " + ", ".join(f"{z:.2f}" for z in zeros))


if __name__ == "__main__":
    main()
