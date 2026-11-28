import numpy as np
A = np.log(72) + np.log(3*np.sqrt(2))/6
N = 400000
n = np.arange(1, N+1, dtype=float)
def s_real(ts, a):
    out = np.empty(len(ts))
    for i in range(0, len(ts), 50):
        tt = ts[i:i+50, None]
        out[i:i+50] = (a[None, :] / (tt*tt + n[None, :]**2)).sum(axis=1)
    return out
ts = np.geomspace(1e-2, 4e4, 6000)
rng = np.random.default_rng(7)
for trial in range(6):
    a = rng.choice([-1.0, 1.0], size=N)
    sv = s_real(ts, a)
    if not np.isfinite(sv).all():
        raise ValueError("non-finite real series values")
    nz = np.flatnonzero(sv)
    signs = np.signbit(sv[nz])
    changes = signs[:-1] != signs[1:]
    left, right = ts[nz[:-1][changes]], ts[nz[1:][changes]]
    zs = np.sqrt(left * right)  # approximate locations for display
    tau = 1.0
    Lt = (1-np.exp(-2*np.pi*tau))*tau*s_real(np.array([tau]), a)[0]
    bound = (A + np.log(1+tau)/6 - np.log(abs(Lt)))/tau
    lower_sum = np.sum(1 / right[left >= tau])
    print(f"trial {trial}: #sign changes in (0.01, 4e4) = {len(zs)}; zeros: {np.round(zs[:12],2)}{'...' if len(zs)>12 else ''}")
    print(f"     reciprocal-zero lower sum = {lower_sum:.4f}  <= Step-5 bound {bound:.4f}")
    if not (np.isfinite(bound) and lower_sum <= bound):
        raise AssertionError(f"trial {trial}: sampled reciprocal-zero bound failed")
# Remark: a_n = 1, zeros on imaginary axis: tan(pi y) = pi y, count with |y| < X
X = 1000
ys = np.linspace(1e-6, X, 2_000_001)
ys = ys[np.abs(ys - np.round(ys)) > 1e-4]
f = np.pi*ys*np.cos(np.pi*ys) - np.sin(np.pi*ys)  # zero iff pi y cot(pi y) = 1 (away from integers)
cnt = np.sum(np.sign(f[:-1]) != np.sign(f[1:]))
print("a_n=1: zeros of s on i(0,X) for X=1000 (counting sign changes of numerator):", cnt)
if cnt != X - 1:
    raise AssertionError(f"expected {X - 1} imaginary-axis sign changes, found {cnt}")
