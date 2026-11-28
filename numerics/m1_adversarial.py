"""M1(b): how many zeros can an adversarial +-1 sequence pack into [T, 2T]?

Simulated annealing over a_1..a_M (M = 12T), with the tail a_n (n > M) fixed at random signs,
maximising the number of robust sign changes of s(t) = sum a_n/(t^2+n^2) on a fine grid in [T, 2T].
A sign change counts only if |s| at both bracketing grid points exceeds a roundoff-safe threshold,
and the final count is re-verified from scratch on a 4x finer grid.
"""
import sys
import time
import numpy as np

N_BG = 2**16


def robust_sign_changes(s, tol):
    ok = (np.abs(s[1:]) > tol) & (np.abs(s[:-1]) > tol)
    return int(np.count_nonzero(ok & (np.signbit(s[1:]) != np.signbit(s[:-1]))))


def s_from_scratch(a_free, tail, t):
    M = len(a_free)
    n2 = np.arange(1, M + 1, dtype=np.float64) ** 2
    n2t = np.arange(M + 1, N_BG + 1, dtype=np.float64) ** 2
    out = np.empty_like(t)
    for i in range(0, len(t), 64):
        tt = (t[i:i + 64, None]) ** 2
        out[i:i + 64] = (a_free / (tt + n2)).sum(axis=1) + (tail / (tt + n2t)).sum(axis=1)
    return out


def anneal(T, steps, restarts, seed):
    rng = np.random.default_rng(seed)
    h = 0.005 if T <= 32 else 0.008
    t = np.arange(T, 2 * T + h / 2, h)
    M = 12 * T
    n = np.arange(1, M + 1, dtype=np.float64)
    K = 1.0 / (t[None, :] ** 2 + n[:, None] ** 2)          # (M, G)
    tail = rng.choice([-1.0, 1.0], size=N_BG - M)
    bg = s_from_scratch(np.zeros(M), tail, t)
    tol = 1e-13 / T
    best = (-1, None)
    for r in range(restarts):
        a = rng.choice([-1.0, 1.0], size=M)
        s = a @ K + bg
        z = robust_sign_changes(s, tol)
        temps = np.geomspace(2.0, 0.05, steps)
        picks = rng.integers(0, M, size=steps)
        u = rng.random(steps)
        for k in range(steps):
            i = picks[k]
            s_new = s - 2.0 * a[i] * K[i]
            z_new = robust_sign_changes(s_new, tol)
            d = z_new - z
            if d >= 0 or u[k] < np.exp(d / temps[k]):
                a[i] = -a[i]
                s, z = s_new, z_new
                if z > best[0]:
                    best = (z, a.copy())
            if k % 10000 == 9999:
                s = a @ K + bg          # reset incremental drift
                z = robust_sign_changes(s, tol)
    # verify best on a 4x finer grid, recomputed from scratch
    zbest, abest = best
    tf = np.arange(T, 2 * T + h / 8, h / 4)
    sf = s_from_scratch(abest, tail, tf)
    zf = robust_sign_changes(sf, tol)
    return zbest, zf, M, len(t)


def main():
    Ts = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [8, 16, 32, 64]
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 120000
    print(f"steps/restart={steps}, restarts=3")
    for T in Ts:
        t0 = time.time()
        zb, zf, M, G = anneal(T, steps, 3, seed=1000 + T)
        print(f"T={T:3d}: best zeros in [T,2T] = {zb:3d} (fine-grid recount {zf:3d}); "
              f"zeros/T = {zf/T:.2f}, zeros/sqrt(T) = {zf/np.sqrt(T):.2f}  [M={M}, grid={G}, {time.time()-t0:.0f}s]",
              flush=True)


if __name__ == "__main__":
    main()
