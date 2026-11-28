# bober-zeros

[![Lean build](https://github.com/stef-al/bober-zeros/actions/workflows/lean.yml/badge.svg)](https://github.com/stef-al/bober-zeros/actions/workflows/lean.yml)

A solution to **Problem 59** of the AIM workshop problem list *"AI and Number Theory"* (May 2026),
posed by Jonathan Bober: for $a_n \in \{\pm1\}$, the real zeros of

$$s(t) = \sum_{n\ge1} \frac{a_n}{t^2+n^2}$$

with $|t| < X$ number $o(X)$. In fact, for any $|a_n| \le 1$ (not all zero), the positive real zeros satisfy
$\sum 1/t_k < \infty$.

| File | Contents |
| --- | --- |
| [`PROOF.md`](PROOF.md) | Human-readable proof (Jensen's formula + a Blaschke bound in the right half-plane) |
| [`Bober.lean`](Bober.lean) | Complete Lean 4 / Mathlib proof, checked by Lean's kernel |
| [`numerics/`](numerics) | Finite-sum experiments and regression tests, including independent evaluations in `numerics/referee/` |

## Status

| Part | State |
| --- | --- |
| Human-readable proof | Complete. An independent AI referee found it correct. Not yet reviewed by a human expert. |
| Lean formalization | **Complete** for the distinct-real-zero count. The build checks the axioms of `Bober.bober` and `Bober.bober_real` against `propext`, `Classical.choice` and `Quot.sound`. |

## The formal statement

```lean
theorem Bober.bober (a : ℕ → ℂ) (ha : ∀ n, a n = 1 ∨ a n = -1) :
    (∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.Finite) ∧
      (fun X : ℝ => ({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℝ)) =o[atTop]
        (fun X : ℝ => X)
```

Here `s a t = ∑' n : ℕ, a n / (t ^ 2 + (n + 1) ^ 2)`, so `a n` is the problem's $a_{n+1}$.
`Bober.bober_real` gives the real-coefficient formulation with $-X<t<X$ and `HasSum … 0`.
The comparison with $1/(n+1)^2$ proves convergence at every real $t$, so this predicate picks out exactly the same zeros.
The proof in Lean follows `PROOF.md`, but takes a cruder route where that is easier to formalize:

| Lemma | Content |
| --- | --- |
| `term_bound`, `norm_G_le` | $G(t) = (1-e^{-2\pi t})\,t\,s(t)/(t+1)^3$ is bounded on $\operatorname{Re} t \ge 0$ (polynomial bounds instead of the paper's logarithmic ones) |
| `differentiableOn_G` | $G$ is analytic on $\operatorname{Re} t > 0$ |
| `blaschke_real_zeros` | Jensen's formula on the unit disk, pulled back by $w \mapsto \tau(1+w)/(1-w)$: $\sum \log\frac{x+\tau}{x-\tau} \le \log\frac{C}{\lvert G(\tau)\rvert}$ over real zeros $x > \tau$ |
| `s_ne_zero_of_small` | no zeros in $[0, 1/2]$ when $\lvert a_1\rvert = 1$, so $\tau = 1/2$ works |
| `summable_inv_posZeros` | $\sum 1/x < \infty$ over the positive zeros, for $\lvert a_n\rvert \le 1$, $\lvert a_1\rvert = 1$ |
| `ncard_isLittleO_of_summable`, `bober` | hence $o(X)$ zeros in $(-X, X)$ ($s$ is even) |

The Lean summability theorem assumes $\lvert a_n\rvert \le 1$ and $\lvert a_1\rvert = 1$ and counts distinct positive zeros.
The written proof also covers every nonzero bounded sequence (by scaling) and counts multiplicities.

On the open right half-plane, Lean's `G` is $\Lambda(t)/(t+1)^3$. At a boundary pole $t=\pm ik$,
Lean's totalized arithmetic gives `G a t = 0`. Step 2 of the written proof uses the analytic
continuation $\Lambda(\pm ik)=\pi a_k$. The Jensen argument evaluates the function inside the half-plane.

## Building the Lean proof

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
# In a shell with elan on PATH:
lake query +Bober:imports | xargs lake exe cache get
lake build
lake env leanchecker -v Bober
```

On Linux the pinned toolchain also includes Nanoda, an independent type checker.
The following command checks both theorems and their transitive dependencies with the three listed axioms.

```sh
set -o pipefail
lake env leanexport Bober -- Bober.bober Bober.bober_real | lake env nanoda_bin verification/nanoda.json
```

Lake reads the pinned dependencies from `lake-manifest.json`. The [workflow](.github/workflows/lean.yml)
performs both proof checks and runs the Python regression tests on pull requests and pushes to `main`.

## Numerical checks

```sh
python3 -m pip install numpy mpmath
python3 -W error -m unittest discover -s numerics -v
python3 numerics/m3_checks.py
```

## Provenance

Found and written by Claude (Anthropic) in a working session with @stef-al on 28 Nov 2026.
An earlier [Hardy-space proof of Problem 59](https://github.com/Robertboy18/aint26-lean-solutions/blob/5d39e3d4d212dbeb39babd145046fe2f79bafb12/Problems/Problem59/Informal/PROOF.md) uses a Fourier–Laplace representation.
Its repository lists the Lean proof of Problem 59 as conditional, with the Hardy–Blaschke step still to be formalized.
`Bober.lean` proves the corresponding Blaschke bound from Mathlib's Jensen formula, so its proof has no such gap.
