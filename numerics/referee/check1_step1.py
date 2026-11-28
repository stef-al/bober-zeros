import numpy as np

# Step 1: worst case over |a_n|<=1 is G(t) = sum_n |t|/|t^2+n^2|.
# Check G(t) <= 12 + 2 log(2|t|+2) whenever dist(t,P) >= 1/4.
N = 200000
n = np.arange(1, N + 1, dtype=float)

def G(t):
    t = complex(t)
    s = np.sum(abs(t) / np.abs(t * t + n * n))
    # tail n > N: |t^2+n^2| >= n^2 - |t|^2 >= (3/4) n^2 when N >= 2|t|
    tail = abs(t) * (4.0 / 3.0) / N
    return s + tail

def distP(t):
    y = t.imag
    m = max(1, round(abs(y)))
    cands = [complex(0, k) for k in (m - 1, m, m + 1) if k >= 1]
    cands += [-c for c in cands]
    return min(abs(t - c) for c in cands)

worst = -1e9
worst_t = None
rng = np.random.default_rng(0)
pts = []
# points at distance exactly 1/4 from poles, all directions
for m in list(range(1, 60)) + [100, 300, 1000, 3000]:
    for ang in np.linspace(0, 2 * np.pi, 49):
        pts.append(complex(0, m) + 0.25 * np.exp(1j * ang))
# imaginary axis, midpoints and general
for y in np.linspace(0, 80, 3201):
    pts.append(complex(0, y))
for x in [0.01, 0.1, 0.25, 0.5, 1, 2, 5, 10, 50]:
    for y in np.linspace(0, 80, 401):
        pts.append(complex(x, y))
for _ in range(3000):
    pts.append(complex(rng.uniform(-30, 30), rng.uniform(-30, 30)))
cnt = 0
for t in pts:
    if distP(t) < 0.25 - 1e-12:
        continue
    cnt += 1
    g = G(t)
    if not np.isfinite(g):
        raise ValueError(f"non-finite majorant at {t}")
    b = 12 + 2 * np.log(2 * abs(t) + 2)
    if g - b > worst:
        worst = g - b
        worst_t = t
        worst_g = g
        worst_b = b
print("points checked:", cnt)
print("max of G(t) - bound:", worst, "at t=", worst_t, "G=", worst_g, "bound=", worst_b)
if worst > 0:
    raise AssertionError(f"the sampled majorant exceeds the Step 1 bound at {worst_t}")

# ratio G / (log(2|t|+2)) asymptotically, on the line Re t=0 at dist 1/4
for m in [10, 100, 1000, 3000]:
    t = complex(0, m + 0.25)
    print(m, "G=", G(t), " 2log(2|t|+2)+12 =", 12 + 2 * np.log(2 * abs(t) + 2))
