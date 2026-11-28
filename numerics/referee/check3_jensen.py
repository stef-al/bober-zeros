import mpmath as mp
import random

# Step 4/5: For finitely supported a (a_n = 0 for n > N, still |a_n|<=1), s = P(u)/Q(u), u = t^2.
# Compute all zeros of s in H and compare the Blaschke sum with U(tau) - log|Lambda(tau)|.
mp.mp.dps = 60
A = mp.log(72) + mp.log(3 * mp.sqrt(2)) / 6

def U(t):
    return A + mp.log(abs(t + 1)) / 6

def polymul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r

def numerator_coeffs(a):
    # P(u) = sum_n a_n prod_{m != n} (u + m^2), a_n integers; coefficients low->high
    N = len(a)
    P = [0] * N
    for k in range(1, N + 1):
        prod = [1]
        for m in range(1, N + 1):
            if m != k:
                prod = polymul(prod, [m * m, 1])
        for i, c in enumerate(prod):
            P[i] += a[k - 1] * c
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    return P

def s_val(t, a):
    return mp.fsum(mp.mpf(a[k - 1]) / (t * t + k * k) for k in range(1, len(a) + 1))

def Lam(t, a):
    return (1 - mp.exp(-2 * mp.pi * t)) * t * s_val(t, a)

def zeros_in_H(a):
    if not any(a):
        raise ValueError("the zero function has no discrete zero set")
    P = numerator_coeffs(a)
    if len(P) == 1:
        return [], []
    coeffs = [mp.mpf(c) for c in reversed(P)]  # high->low
    roots = mp.polyroots(coeffs, maxsteps=2000, extraprec=2000)
    zs = []
    for u in roots:
        t = mp.sqrt(u)  # principal branch: Re t >= 0
        if mp.re(t) > mp.mpf(10) ** (-30):
            zs.append(t)
    return zs, roots

def main():
    random.seed(3)
    tests = []
    for N in [8, 15, 25, 35]:
        for trial in range(3):
            tests.append([random.choice([-1, 1]) for _ in range(N)])
    # structured ones
    tests.append([1] * 20)
    tests.append([(-1) ** k for k in range(1, 21)])
    tests.append([1] * 5 + [-1] * 30)
    tests.append([1 if (k // 3) % 2 == 0 else -1 for k in range(1, 36)])
    tests.append([1 if (int(mp.sqrt(k)) % 2 == 0) else -1 for k in range(1, 36)])

    worst = None
    for a in tests:
        zs, roots = zeros_in_H(a)
        # verify roots
        maxres = max((abs(s_val(t, a)) for t in zs), default=0)
        nreal = sum(1 for t in zs if abs(mp.im(t)) < mp.mpf(10) ** (-20))
        for tau in [mp.mpf("0.3"), mp.mpf(1), mp.mpf(3), mp.mpf(10)]:
            Lt = Lam(tau, a)
            if Lt == 0:
                continue
            lhs = mp.fsum(mp.log(abs((t + tau) / (t - tau))) for t in zs)
            rhs = U(tau) - mp.log(abs(Lt))
            realsum = mp.fsum(tau / mp.re(t) for t in zs if abs(mp.im(t)) < 1e-20 and mp.re(t) > tau)
            ok = lhs <= rhs and realsum <= lhs + 1e-30
            slack = rhs - lhs
            if worst is None or slack < worst[0]:
                worst = (slack, len(a), tau)
            if not ok:
                raise AssertionError(f"Jensen bound failed for {a} at tau={tau}: {lhs}, {rhs}")
        print(f"N={len(a):2d} #zeros in H={len(zs):2d} (real:{nreal}) max|s(zero)|={mp.nstr(maxres,3)}  "
              f"tau=1: Blaschke sum={mp.nstr(mp.fsum(mp.log(abs((t + 1) / (t - 1))) for t in zs),6)}  "
              f"bound={mp.nstr(U(1) - mp.log(abs(Lam(mp.mpf(1), a))),6)}")
    print("min slack (rhs-lhs):", worst)


if __name__ == "__main__":
    main()
