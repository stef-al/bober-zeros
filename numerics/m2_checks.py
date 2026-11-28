"""M2 numerical sanity checks for the reduction lemma.

g(u) = e^u s(e^u) = 1/2 * sum_n (a_n/n) sech(u - log n),  analytic on |Im u| < pi/2.

(A) Strip bound:      |g(x+iy)| <= (pi/2)/cos(y)                    [Lemma 1]
(B) Zero bound:       N(T) <= 3 + log+(1/(t*|s(t*)|)) for every t* in [1.2172T, 1.6431T]   [Lemma 2]
(C) Converse:         k zeros in [T,2T]  =>  t|s(t)| <= 22.21 e^{-0.772 k} on all of [T,2T] [Lemma 3]
"""
import numpy as np
from m1_baseline import sequences, s_on_grid, sign_change_brackets, N

C_M = np.pi / (2 * np.cos(1.5))            # 22.206...
KAPPA = np.log(1.5 / np.log(2))            # 0.77198...


def g_complex(a, u, chunk=16):
    n = np.arange(1, len(a) + 1, dtype=np.float64)
    w, logn = a / n, np.log(n)
    out = np.empty(len(u), dtype=np.complex128)
    for i in range(0, len(u), chunk):
        out[i:i + chunk] = 0.5 * (w / np.cosh(u[i:i + chunk, None] - logn)).sum(axis=1)
    return out


def main():
    rng = np.random.default_rng(7)
    seqs = sequences(N, np.random.default_rng(20261128))
    seqs["all ones (extremal)"] = np.ones(N)

    print(f"C_M = pi/(2cos1.5) = {C_M:.4f},  kappa = log(1.5/log2) = {KAPPA:.5f}")
    print("\n(A) strip bound |g(x+iy)| cos(y) / (pi/2) <= 1   [600 random points, x in [-2,7], |y| < 1.5]")
    x = rng.uniform(-2, 7, 600)
    y = rng.uniform(-1.5, 1.5, 600)
    u = x + 1j * y
    worstA = 0.0
    for name, a in seqs.items():
        r = np.abs(g_complex(a, u)) * np.cos(y) / (np.pi / 2)
        if not np.all(r <= 1):
            raise AssertionError(f"{name}: strip bound failed for the finite sum")
        worstA = max(worstA, r.max())
        print(f"   {name:22s} max ratio = {r.max():.4f}")
    print(f"   => worst ratio over all sequences: {worstA:.4f}  ({'PASS' if worstA <= 1 else 'FAIL'})")

    print("\n(B),(C) per dyadic window [T,2T], T = 1,2,...,128")
    fails = 0
    rows = []
    for name, a in seqs.items():
        for j in range(8):
            T = 2.0 ** j
            t = np.linspace(T, 2 * T, 2001)
            s = s_on_grid(a, t)
            left, _ = sign_change_brackets(t, s)
            k = len(left)
            tm = np.linspace(1.2172 * T, 1.6431 * T, 401)
            gm = np.abs(tm * s_on_grid(a, tm))
            m = gm.max()
            boundB = 3 + max(0.0, np.log(1 / m))
            okB = k <= boundB
            maxg = np.abs(t * s).max()
            boundC = C_M * np.exp(-KAPPA * k)
            okC = maxg <= boundC
            fails += (not okB) + (not okC)
            if k > 0:
                rows.append((name, int(T), k, boundB, maxg, boundC))
    for name, T, k, bB, mg, bC in rows:
        print(f"   {name:22s} T={T:3d}: zeros>={k}, Lemma-2 bound {bB:5.2f};  max t|s| = {mg:.2e} <= {bC:.2f} (Lemma 3)")
    print(f"   windows checked: {len(seqs)*8}, windows containing zeros: {len(rows)}, violations: {fails}")
    if fails:
        raise AssertionError(f"{fails} sampled window bounds failed")


if __name__ == "__main__":
    main()
