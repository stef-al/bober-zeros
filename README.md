# bober-zeros

A solution to **Problem 59** of the AIM workshop problem list *"AI and Number Theory"* (May 2026),
posed by Jonathan Bober: for $a_n \in \{\pm1\}$, the real zeros of

$$s(t) = \sum_{n\ge1} \frac{a_n}{t^2+n^2}$$

with $|t| < X$ number $o(X)$. In fact, for any $|a_n| \le 1$ (not all zero), the positive real zeros satisfy
$\sum 1/t_k < \infty$.

| File | Contents |
| --- | --- |
| [`PROOF.md`](PROOF.md) | Human-readable proof (Jensen's formula + a Blaschke bound in the right half-plane) |
| [`Bober.lean`](Bober.lean) | Lean 4 / Mathlib formalization |
| [`numerics/`](numerics) | Numerical checks of every inequality; `numerics/referee/` holds the independent referee's checks |

## Status

| Part | State |
| --- | --- |
| Human-readable proof | Complete. An independent AI referee found it correct. Not yet reviewed by a human expert. |
| Lean formalization | Full proof written (no `sorry`); being checked by CI. The formal route uses cruder polynomial bounds and covers `‖a 0‖ = 1`, `‖a n‖ ≤ 1`. |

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
