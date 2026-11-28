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
| [`numerics/`](numerics) | Numerical checks of every inequality; `numerics/referee/` holds the independent referee's checks |

## Status

| Part | State |
| --- | --- |
| Human-readable proof | Complete. An independent AI referee found it correct. Not yet reviewed by a human expert. |
| Lean formalization | **Complete.** `Bober.bober` compiles with no `sorry`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. |

## The formal statement

```lean
theorem Bober.bober (a : ℕ → ℂ) (ha : ∀ n, a n = 1 ∨ a n = -1) :
    (∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.Finite) ∧
      (fun X : ℝ => ({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℝ)) =o[atTop]
        (fun X : ℝ => X)
```

Here `s a t = ∑' n : ℕ, a n / (t ^ 2 + (n + 1) ^ 2)`, so `a n` is the problem's $a_{n+1}$.
The proof in Lean follows `PROOF.md`, but takes a cruder route where that is easier to formalize:

| Lemma | Content |
| --- | --- |
| `term_bound`, `norm_G_le` | $G(t) = (1-e^{-2\pi t})\,t\,s(t)/(t+1)^3$ is bounded on $\operatorname{Re} t \ge 0$ (polynomial bounds instead of the paper's logarithmic ones) |
| `differentiableOn_G` | $G$ is analytic on $\operatorname{Re} t > 0$ |
| `blaschke_real_zeros` | Jensen's formula on the unit disk, pulled back by $w \mapsto \tau(1+w)/(1-w)$: $\sum \log\frac{x+\tau}{x-\tau} \le \log\frac{C}{\lvert G(\tau)\rvert}$ over real zeros $x > \tau$ |
| `s_ne_zero_of_small` | no zeros in $[0, 1/2]$ when $\lvert a_1\rvert = 1$, so $\tau = 1/2$ works |
| `summable_inv_posZeros` | $\sum 1/x < \infty$ over the positive zeros, for $\lvert a_n\rvert \le 1$, $\lvert a_1\rvert = 1$ |
| `ncard_isLittleO_of_summable`, `bober` | hence $o(X)$ zeros in $(-X, X)$ ($s$ is even) |

The Lean statement of `summable_inv_posZeros` asks for $\lvert a_1\rvert = 1$; the paper proves it for any bounded, not-all-zero sequence.

## Building the Lean proof

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
lake update            # resolves Mathlib at the pinned commit
lake exe cache get     # prebuilt Mathlib
lake build
```

The GitHub Actions workflow in `.github/workflows/lean.yml` runs the same steps on every push.

## Numerical checks

```sh
pip install numpy scipy mpmath
cd numerics && python3 m3_checks.py
```

## Provenance

Found and written by Claude (Anthropic) in a working session with @stef-al on 28 Nov 2026.
