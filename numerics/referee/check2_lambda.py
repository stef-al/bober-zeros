import numpy as np

# Step 2/3: |Lambda(t)| <= 6(12+2log(2|t|+3)) on Re t >= 0, and log+|Lambda| <= U(t).
N = 100000
n = np.arange(1, N + 1, dtype=float)
rng = np.random.default_rng(1)

def make_seqs():
    seqs = {}
    seqs["ones"] = np.ones(N, dtype=complex)
    seqs["alt"] = (-1.0) ** n + 0j
    seqs["rand"] = rng.choice([-1.0, 1.0], size=N) + 0j
    seqs["phase"] = np.exp(2j * np.pi * rng.random(N))
    # adversarial for a point near y0: a_n = sign(n - y0) maximizes |sum 1/(n-y0)|-ish
    y0 = 500.5
    seqs["adv500"] = np.sign(n - y0) + 0j
    seqs["adv5000"] = np.sign(n - 5000.5) + 0j
    return seqs

def Lam(t, a, n2=None):
    t = complex(t)
    if n2 is None:
        n2 = np.arange(1, len(a) + 1, dtype=float) ** 2
    p = round(t.imag)
    m = abs(p)
    d = t - 1j * p
    E = -np.expm1(-2 * np.pi * d)
    den = t * t + n2
    if 1 <= m <= len(a) and abs(d) < 0.3:
        # t/(t²+m²) = (1/(t-ip) + 1/(t+ip))/2. Cancel before dividing.
        den[m - 1] = np.inf
        slope = E / d if d != 0 else 2 * np.pi
        sing = a[m - 1] * (slope + E / (t + 1j * p)) / 2
        return sing + E * t * np.sum(a / den)
    return E * t * np.sum(a / den)


def main():
    n2 = n ** 2
    A = np.log(72) + np.log(3 * np.sqrt(2)) / 6
    print("A =", A)
    seqs = make_seqs()
    pts = []
    for y in np.concatenate([np.linspace(0, 60, 2401), np.linspace(490, 510, 801), np.linspace(4990, 5010, 401)]):
        for x in [0.0, 1e-3, 0.05, 0.25, 1.0, 3.0]:
            pts.append(complex(x, y))
    for y in [0.0, 10.0, 500.5, 5000.5]:
        for x in np.linspace(0, 200, 81):
            pts.append(complex(x, y))
    for k in [1, 2, 3, 7, 500, 501, 5000]:
        pts.append(complex(0, k))  # exactly at pole: Lambda = pi a_k
    for name, a in seqs.items():
        worst_ratio = 0
        worst_U = -1e9
        for t in pts:
            if abs(t) > 9000:
                continue
            L = Lam(t, a, n2)
            if not np.isfinite(L):
                raise ValueError(f"{name}: non-finite Lambda at {t}")
            b = 6 * (12 + 2 * np.log(2 * abs(t) + 3))
            r = abs(L) / b
            if r > worst_ratio:
                worst_ratio, wt, wL = r, t, abs(L)
            d = max(0.0, np.log(abs(L)) if abs(L) > 0 else -np.inf) - (A + np.log(abs(t + 1)) / 6)
            if d > worst_U:
                worst_U, wtU = d, t
        if worst_ratio > 1 or worst_U > 0:
            raise AssertionError(f"{name}: growth bound failed at {wt} or {wtU}")
        print(f"{name:8s} max |Lam|/bound = {worst_ratio:.4f} at t={wt} (|Lam|={wL:.3f});  max log+|Lam|-U = {worst_U:.3f} at {wtU}")
    # check Lambda(ik) = pi a_k
    a = seqs["phase"]
    for k in [1, 2, 3, 7, 500]:
        values = [Lam(1j * k, a, n2), Lam(-1j * k, a, n2)]
        np.testing.assert_allclose(values, np.pi * a[k - 1], rtol=1e-14, atol=0)
        print(k, *values)


if __name__ == "__main__":
    main()
