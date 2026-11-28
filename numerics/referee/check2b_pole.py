import numpy as np
N = 100000
n = np.arange(1, N + 1, dtype=float)
rng = np.random.default_rng(1)
a = np.exp(2j * np.pi * rng.random(N))
def Lam(t, a):
    t = complex(t)
    m = int(round(abs(t.imag)))
    p = np.sign(t.imag) * m
    d = t - 1j * p
    mask = np.ones(N, bool); mask[m - 1] = False
    rest = np.sum(a[mask] * t / (t * t + n[mask] ** 2))
    E = -np.expm1(-2 * np.pi * d)
    Ed_over_d = (-np.expm1(-2 * np.pi * d) / d) if d != 0 else 2 * np.pi
    sing = a[m - 1] * t / (t + 1j * p) * Ed_over_d
    return sing + E * rest
for k in [1, 2, 3, 7, 500, 5000]:
    poles = [Lam(1j * k, a), Lam(-1j * k, a)]
    np.testing.assert_allclose(poles, np.pi * a[k - 1], rtol=1e-14, atol=0)
    print(k, np.round(poles, 10), np.round(np.pi * a[k - 1], 10))
    # continuity check near the pole
    print("   near:", np.round(Lam(complex(1e-7, k + 1e-7), a), 6))
