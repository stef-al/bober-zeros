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

def Lam(t, a):
    t = complex(t)
    m = int(round(abs(t.imag)))
    # 1 - e^{-2 pi t}
    E = -np.expm1(-2 * np.pi * t)
    terms = a * t / (t * t + n * n)
    if m >= 1 and abs(t - 1j * np.sign(t.imag) * m) < 0.3:
        # treat nearest singular term separately: t/(t^2+m^2) = t/((t-ip)(t+ip)), p = sign*m
        p = np.sign(t.imag) * m
        d = t - 1j * p
        Ed = -np.expm1(-2 * np.pi * d)  # equals 1-e^{-2pi t} since e^{-2pi i p}=1
        sing = a[m - 1] * t / (t + 1j * p) * (Ed / d if d != 0 else 2 * np.pi)
        rest = np.sum(terms) - terms[m - 1]
        return sing + E * rest
    return E * np.sum(terms)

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
        L = Lam(t, a)
        b = 6 * (12 + 2 * np.log(2 * abs(t) + 3))
        r = abs(L) / b
        if r > worst_ratio:
            worst_ratio, wt, wL = r, t, abs(L)
        d = max(0.0, np.log(abs(L)) if abs(L) > 0 else -np.inf) - (A + np.log(abs(t + 1)) / 6)
        if d > worst_U:
            worst_U, wtU = d, t
    print(f"{name:8s} max |Lam|/bound = {worst_ratio:.4f} at t={wt} (|Lam|={wL:.3f});  max log+|Lam|-U = {worst_U:.3f} at {wtU}")
# check Lambda(ik) = pi a_k
a = seqs["phase"]
for k in [1, 2, 3, 7, 500]:
    print(k, Lam(complex(0, k), a), np.pi * a[k - 1], Lam(complex(0, -k), a))
