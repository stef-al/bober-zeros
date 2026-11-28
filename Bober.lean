/-
# Bober's problem (AIM "AI and Number Theory" problem list, May 2026, problem 59)

For `a n ∈ {±1}`, `s(t) = ∑_{n ≥ 1} a_n / (t² + n²)` has `o(X)` real zeros with `|t| < X`.

The paper proof (see the accompanying write-up) shows more: for any `|a_n| ≤ 1`, not all zero,
the positive real zeros `t_k` satisfy `∑ 1/t_k < ∞`.

## STATUS
This file is a **formal blueprint**: precise Lean statements of the theorem and of every proof step,
written against Mathlib commit `14d32ecef4abe0099411353a190e98df56173621` (2026-11-28,
toolchain `leanprover/lean4:v4.37.0-rc1`), with the Mathlib lemmas each step should use.
It has **not been compiled**: the sandbox it was written in could not download the Lean toolchain
or the Mathlib build cache. Every `sorry` is an unproved step. Nothing here is machine-checked yet.

Paper step ↔ Lean name:
* Step 0  (series converges off the poles)          `summable_s`
* Step 1  (growth away from the poles)              `norm_F_le`
* Step 2  (an entire function Λ, its growth)        `differentiable_lam`, `differentiable_Lam`,
                                                    `Lam_eq`, `Lam_I_mul`, `norm_Lam_le`
* Step 3  (harmonic majorant)                       `log_norm_Lam_le`
* Step 4  (Blaschke bound via Jensen's formula)     `blaschke_real_zeros`
* Step 5  (conclusion)                              `div_le_log`, `finite_posZeros_Iic`,
                                                    `summable_inv_posZeros`
* o(X)                                              `ncard_isLittleO_of_summable`, `bober`
-/
import Mathlib

open Complex Filter Topology Metric Asymptotics
open scoped Real

noncomputable section

namespace Bober

/-! ## Definitions -/

/-- The paper's index `n ≥ 1` is `n + 1` here, with `n : ℕ`. -/
def m (n : ℕ) : ℂ := (n : ℂ) + 1

/-- `s(t) = ∑_{n ≥ 1} a_n / (t² + n²)`. -/
def s (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' n : ℕ, a n / (t ^ 2 + m n ^ 2)

/-- `F(t) = t · s(t)`. -/
def F (a : ℕ → ℂ) (t : ℂ) : ℂ := t * s a t

/-- The pole set `P = {± i n : n ≥ 1}`. -/
def P : Set ℂ := {z | ∃ n : ℕ, z = I * m n ∨ z = -(I * m n)}

/-- `g(t) = 1 - e^{-2πt}`; it vanishes (simply) exactly on `iℤ`. -/
def g (t : ℂ) : ℂ := 1 - exp (-(2 * π * t))

/-- `λ_n(t) = (1 - e^{-2πt}) · t / (t² + n²)`, written with `dslope` so that it is visibly entire:
`t/(t² + n²) = ½ (1/(t - i n) + 1/(t + i n))` and `g(± i n) = 0`. -/
def lam (n : ℕ) (t : ℂ) : ℂ := (dslope g (I * m n) t + dslope g (-(I * m n)) t) / 2

/-- `Λ(t) = ∑ a_n λ_n(t)`; off the poles it equals `(1 - e^{-2πt}) · F(t)` (`Lam_eq`). -/
def Lam (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' n : ℕ, a n * lam n t

/-- Positive real zeros of `s`. -/
def posZeros (a : ℕ → ℂ) : Set ℝ := {x : ℝ | 0 < x ∧ s a (x : ℂ) = 0}

/-- The constant `A = log 72 + (1/6) log(3√2) ≈ 4.52` of Step 3. -/
def A : ℝ := Real.log 72 + Real.log (3 * Real.sqrt 2) / 6

/-! ## Step 0–2: the series, its growth, and the entire function Λ -/

/-- **Step 0.** Off the poles the series defining `s` converges absolutely: its terms are
`O(1/n²)`. (Compare with `hasSum_zeta_two`; `Summable.of_norm_bounded_eventually`.) -/
theorem summable_s (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : t ∉ P) :
    Summable (fun n : ℕ => a n / (t ^ 2 + m n ^ 2)) := by
  sorry

/-- **Step 1 (growth away from the poles).** If `dist(t, P) ≥ 1/4` then
`‖F(t)‖ ≤ 12 + 2 log(2‖t‖ + 2)`.
Plan: by oddness reduce to `0 ≤ re t`; split on the sign of `im t`; for `n ≤ 2‖t‖` bound the
term by `1/max(1/4, |im t - n|)` (at most two `n` per unit interval, harmonic sum:
`harmonic_le_one_add_log`); for `n > 2‖t‖` bound it by `2‖t‖/n²` (tail of `hasSum_zeta_two`). -/
theorem norm_F_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ}
    (ht : ∀ p ∈ P, (1 : ℝ) / 4 ≤ ‖t - p‖) :
    ‖F a t‖ ≤ 12 + 2 * Real.log (2 * ‖t‖ + 2) := by
  sorry

/-- Each `λ_n` is entire: `g` is entire, so `dslope g c` is entire (`differentiableOn_dslope`
with `s = univ`). -/
theorem differentiable_lam (n : ℕ) : Differentiable ℂ (lam n) := by
  sorry

/-- **Step 2a.** `Λ` is entire: on each ball `ball 0 R`, `‖a_n λ_n(t)‖ ≤ C_R / (n+1)²` for large `n`,
so `differentiableOn_tsum_of_summable_norm` applies. -/
theorem differentiable_Lam (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) : Differentiable ℂ (Lam a) := by
  sorry

/-- **Step 2b.** Off the poles, `Λ(t) = (1 - e^{-2πt}) · F(t)` (unfold `dslope` with
`dslope_of_ne`, use `g(± i n) = 0`, and the partial fraction `t/(t²+m²) = ½(1/(t-im) + 1/(t+im))`). -/
theorem Lam_eq (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : t ∉ P) :
    Lam a t = g t * F a t := by
  sorry

/-- **Step 2c.** The value at a cancelled pole: `Λ(i n) = π a_n`
(only the `n`-th term survives; `dslope g c c = deriv g c = 2π e^{-2πc} = 2π` at `c = i n`). -/
theorem Lam_I_mul (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (n : ℕ) :
    Lam a (I * m n) = π * a n := by
  sorry

/-- **Step 2d (growth on the closed right half-plane).** Step 1, `‖g t‖ ≤ 1 + e^{π/2} < 6` on
`re t ≥ -1/4`, and the maximum modulus principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le`) on the disks of radius `1/4` around the poles. -/
theorem norm_Lam_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : 0 ≤ t.re) :
    ‖Lam a t‖ ≤ 6 * (12 + 2 * Real.log (2 * ‖t‖ + 3)) := by
  sorry

/-! ## Step 3: the harmonic majorant -/

/-- **Step 3.** `log ‖Λ(t)‖ ≤ A + (1/6) log ‖t + 1‖` for `re t ≥ 0`
(from `norm_Lam_le`, `Real.log_le_sub_one_of_pos`, and `2‖t‖ + 3 ≤ 3√2 ‖t + 1‖` when `re t ≥ 0`).
Mathlib's `Real.log 0 = 0` makes the statement hold at zeros of `Λ` too. -/
theorem log_norm_Lam_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : 0 ≤ t.re) :
    Real.log ‖Lam a t‖ ≤ A + Real.log ‖t + 1‖ / 6 := by
  sorry

/-! ## Step 4: the Blaschke bound (general complex analysis) -/

/-- **Step 4 (Blaschke bound for real zeros in the right half-plane).**
Let `f` be entire with `log ‖f t‖ ≤ B + c log ‖t + 1‖` on `re t ≥ 0`, and `f τ ≠ 0` with `τ > 0`.
Then for every finite set `S` of real zeros `x > τ` of `f`,
`∑_{x ∈ S} log((x + τ)/(x - τ)) ≤ B + c log(τ + 1) - log ‖f τ‖`.
Plan: put `φ w = τ (1 + w)/(1 - w)` (the disk onto the right half-plane, `φ 0 = τ`), choose `r < 1`
with `|(x - τ)/(x + τ)| < r` for all `x ∈ S`, apply Jensen's formula
`AnalyticOnNhd.circleAverage_log_norm` to `f ∘ φ` on `closedBall 0 r` (each `x ∈ S` contributes
`divisor ≥ 1` times `log (r / |(x-τ)/(x+τ)|)`), bound the circle average with
`circleAverage_mono_on_of_le_circle`, and evaluate the average of the majorant with
`AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` applied to `w ↦ (τ+1) + (τ-1) w` and `w ↦ 1 - w`
(no zeros in `closedBall 0 r`). Finally let `r → 1`. -/
theorem blaschke_real_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B c τ : ℝ} (hc : 0 ≤ c)
    (hτ : 0 < τ) (hbound : ∀ t : ℂ, 0 ≤ t.re → Real.log ‖f t‖ ≤ B + c * Real.log ‖t + 1‖)
    (hfτ : f (τ : ℂ) ≠ 0) (S : Finset ℝ) (hS : ∀ x ∈ S, τ < x ∧ f (x : ℂ) = 0) :
    ∑ x ∈ S, Real.log ((x + τ) / (x - τ)) ≤ B + c * Real.log (τ + 1) - Real.log ‖f (τ : ℂ)‖ := by
  sorry

/-! ## Step 5: conclusion -/

/-- **Step 5 inequality.** For `0 < τ < x`: `τ/x ≤ log((x + τ)/(x - τ))`,
since `log(1/w) ≥ 1 - w = 2τ/(x + τ) ≥ τ/x` for `w = (x - τ)/(x + τ)` (`Real.log_le_sub_one_of_pos`). -/
theorem div_le_log {τ x : ℝ} (hτ : 0 < τ) (hx : τ < x) :
    τ / x ≤ Real.log ((x + τ) / (x - τ)) := by
  sorry

/-- A nonzero coefficient gives a point `τ > 0` with `s(τ) ≠ 0`: otherwise `Λ` would vanish on
`(0, ∞)`, hence everywhere (identity theorem, `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`),
contradicting `Lam_I_mul`. For `a_n ∈ {±1}` one can simply take `τ = 1/2`:
`|s(1/2)| ≥ 1/(1/4 + 1) - (π²/6 - 1) > 0` by `hasSum_zeta_two`. -/
theorem exists_s_ne_zero (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ∃ n, a n ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ s a (τ : ℂ) ≠ 0 := by
  sorry

/-- Zeros in `(0, τ]` are finitely many: they are zeros of the nonzero entire function `Λ`
in a compact set (finiteness of the divisor on compact sets). -/
theorem finite_posZeros_Iic (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ∃ n, a n ≠ 0) (τ : ℝ) :
    (posZeros a ∩ Set.Iic τ).Finite := by
  sorry

/-- **Main theorem.** For `|a_n| ≤ 1`, not all zero, the positive real zeros of `s` have summable
reciprocals. Assembly: pick `τ` from `exists_s_ne_zero`; every positive zero is a zero of `Λ`
(`Lam_eq`, `g x > 0` for `x > 0`); apply `blaschke_real_zeros` with `B = A`, `c = 1/6`
(`log_norm_Lam_le`) to every finite set of zeros `> τ`, then `div_le_log` and `summable_of_sum_le`;
the zeros in `(0, τ]` are finite (`finite_posZeros_Iic`). -/
theorem summable_inv_posZeros (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ∃ n, a n ≠ 0) :
    Summable (fun x : posZeros a => 1 / (x : ℝ)) := by
  sorry

/-! ## From `∑ 1/t_k < ∞` to `o(X)` -/

/-- **Counting lemma.** If positive reals `Z` have summable reciprocals, then `Z ∩ (-∞, X]` is finite
and its size is `o(X)`: `#(Z ∩ (0, X]) ≤ #(Z ∩ (0, Y]) + X ∑_{z > Y} 1/z`. -/
theorem ncard_isLittleO_of_summable {Z : Set ℝ} (hpos : ∀ x ∈ Z, 0 < x)
    (hsum : Summable (fun x : Z => 1 / (x : ℝ))) :
    (∀ X : ℝ, (Z ∩ Set.Iic X).Finite) ∧
      (fun X : ℝ => ((Z ∩ Set.Iic X).ncard : ℝ)) =o[atTop] (fun X : ℝ => X) := by
  sorry

/-- **Bober's problem.** For `a_n ∈ {±1}`, the real zeros of `s` in `(-X, X)` are finitely many and
their number is `o(X)` (use evenness of `s`, `s(0) ≠ 0`, and `ncard_isLittleO_of_summable`). -/
theorem bober (a : ℕ → ℂ) (ha : ∀ n, a n = 1 ∨ a n = -1) :
    (∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.Finite) ∧
      (fun X : ℝ => ({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℝ)) =o[atTop] (fun X : ℝ => X) := by
  sorry

end Bober
