module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.LinearCombination

/-!
# Bober's problem (AIM "AI and Number Theory" problem list, May 2026, Problem 59)

For `a n ∈ {1, -1}` the function `s(t) = ∑_{n ≥ 1} a_n / (t² + n²)` (here indexed from `n = 0`
with `m n = n + 1`) has `o(X)` real zeros in `|t| < X`.

The formal proof follows `PROOF.md`, with cruder (polynomial instead of logarithmic) constants,
which is all the argument needs:

* `G(t) = (1 - e^{-2πt}) · t · s(t) / (t+1)³` is analytic and bounded on the right half-plane
  (`differentiableOn_G`, `norm_G_le`). The factor `1 - e^{-2πt}` vanishes at the poles `±i(n+1)`
  of `s`, which lie on the boundary.
* Jensen's formula on the unit disk, pulled back by `w ↦ τ(1+w)/(1-w)`, gives the Blaschke-type
  bound `∑ log((x+τ)/(x-τ)) ≤ log(C/|G(τ)|)` over real zeros `x > τ` (`blaschke_real_zeros`).
* With `τ = 1/2` (there are no zeros in `(0, 1/2]` when `‖a 0‖ = 1`) this gives
  `∑ 1/x < ∞` over the positive zeros (`summable_inv_posZeros`), hence `o(X)` zeros (`bober`).
-/

@[expose] public section

open Complex Filter Topology Metric Asymptotics
open scoped Real

noncomputable section

namespace Bober

/-! ## Definitions -/

/-- `m n = n + 1`, so that `n` ranges over `ℕ` while the problem's index ranges over `n ≥ 1`. -/
def m (n : ℕ) : ℂ := (n : ℂ) + 1

/-- Bober's function `s(t) = ∑ a_n / (t² + (n+1)²)`. -/
def s (a : ℕ → ℂ) (t : ℂ) : ℂ := ∑' n : ℕ, a n / (t ^ 2 + m n ^ 2)

/-- The factor killing the poles `±i(n+1)`. -/
def g (t : ℂ) : ℂ := 1 - Complex.exp (-(2 * π * t))

/-- A bounded analytic function on the right half-plane whose zeros contain those of `s`. -/
def G (a : ℕ → ℂ) (t : ℂ) : ℂ := g t * t * s a t / (t + 1) ^ 3

/-- The positive real zeros of `s`. -/
def posZeros (a : ℕ → ℂ) : Set ℝ := {x : ℝ | 0 < x ∧ s a (x : ℂ) = 0}

/-- The open right half-plane. -/
def RHP : Set ℂ := {t : ℂ | 0 < t.re}

/-- The map from the unit disk onto the right half-plane with `phi τ 0 = τ`. -/
def phi (τ : ℝ) (w : ℂ) : ℂ := τ * (1 + w) / (1 - w)

/-- The bound for `G` on the closed right half-plane. -/
def CG : ℝ := 512 * 27 * (π ^ 2 / 6)

/-! ## Elementary facts -/

lemma m_eq (n : ℕ) : m n = (((n : ℝ) + 1 : ℝ) : ℂ) := by
  simp [m]

lemma isOpen_RHP : IsOpen RHP := by
  unfold RHP
  exact isOpen_lt continuous_const Complex.continuous_re

lemma hasSum_inv_sq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

lemma summable_inv_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) :=
  hasSum_inv_sq.summable

/-- The basic lower bound for `‖t² + μ²‖` away from the zeros `±iμ`. -/
lemma key_lower {t : ℂ} {μ d : ℝ} (hμ : 1 ≤ μ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (h1 : d ≤ ‖t - I * μ‖) (h2 : d ≤ ‖t + I * μ‖) :
    d ^ 2 * μ ^ 2 ≤ 4 * (‖t‖ + 1) ^ 2 * ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by
  have hnt := norm_nonneg t
  have hN := norm_nonneg (t ^ 2 + (μ : ℂ) ^ 2)
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  by_cases hcase : 2 * (‖t‖ + 1) ≤ μ
  · have hμ2 : ‖(μ : ℂ) ^ 2‖ = μ ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have htri := norm_sub_le (t ^ 2 + (μ : ℂ) ^ 2) (t ^ 2)
    rw [add_sub_cancel_left, hμ2, norm_pow] at htri
    have ht2 : ‖t‖ ^ 2 ≤ μ ^ 2 / 4 := by nlinarith
    have h3 : 3 * μ ^ 2 / 4 ≤ ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by linarith
    have h4 : 1 ≤ (‖t‖ + 1) ^ 2 := by nlinarith
    have h5 : ‖t ^ 2 + (μ : ℂ) ^ 2‖ ≤ (‖t‖ + 1) ^ 2 * ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by nlinarith
    have h6 : d ^ 2 * μ ^ 2 ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
    nlinarith
  · have hcase' : μ < 2 * (‖t‖ + 1) := not_le.mp hcase
    have hfac : t ^ 2 + (μ : ℂ) ^ 2 = (t - I * μ) * (t + I * μ) := by
      linear_combination (μ : ℂ) ^ 2 * I_sq
    have hprod : d * d ≤ ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by
      rw [hfac, norm_mul]
      exact mul_le_mul h1 h2 hd0.le (norm_nonneg _)
    have hμsq : μ ^ 2 ≤ 4 * (‖t‖ + 1) ^ 2 := by nlinarith
    calc d ^ 2 * μ ^ 2 ≤ d ^ 2 * (4 * (‖t‖ + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hμsq (sq_nonneg d)
      _ = 4 * (‖t‖ + 1) ^ 2 * (d * d) := by ring
      _ ≤ 4 * (‖t‖ + 1) ^ 2 * ‖t ^ 2 + (μ : ℂ) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hprod (by positivity)

/-! ## The factor `g` -/

lemma exp_two_pi_I_m (n : ℕ) : Complex.exp (2 * π * (I * m n)) = 1 := by
  rw [← Complex.exp_nat_mul_two_pi_mul_I (n + 1)]
  congr 1
  simp only [m]
  push_cast
  ring

lemma g_add_I_m (t : ℂ) (n : ℕ) : g (t + I * m n) = g t := by
  unfold g
  have h : -(2 * (π : ℂ) * (t + I * m n)) = -(2 * π * t) + -(2 * π * (I * m n)) := by ring
  rw [h, Complex.exp_add, Complex.exp_neg (2 * π * (I * m n)), exp_two_pi_I_m, inv_one, mul_one]

lemma g_sub_I_m (t : ℂ) (n : ℕ) : g (t - I * m n) = g t := by
  have h := g_add_I_m (t - I * m n) n
  rw [sub_add_cancel] at h
  exact h.symm

lemma norm_g_le_of_small {u : ℂ} (hu : ‖u‖ ≤ 1 / 8) : ‖g u‖ ≤ 4 * π * ‖u‖ := by
  have hnorm : ‖-(2 * (π : ℂ) * u)‖ = 2 * π * ‖u‖ := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hx : ‖-(2 * (π : ℂ) * u)‖ ≤ 1 := by
    rw [hnorm]
    have h1 := Real.pi_lt_four
    have h2 := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
    nlinarith [norm_nonneg u]
  have h := Complex.norm_exp_sub_one_le hx
  unfold g
  calc ‖1 - Complex.exp (-(2 * (π : ℂ) * u))‖ = ‖Complex.exp (-(2 * (π : ℂ) * u)) - 1‖ :=
        norm_sub_rev _ _
    _ ≤ 2 * ‖-(2 * (π : ℂ) * u)‖ := h
    _ = 4 * π * ‖u‖ := by rw [hnorm]; ring

lemma re_neg_two_pi_mul (t : ℂ) : (-(2 * (π : ℂ) * t)).re = -(2 * π * t.re) := by
  simp [Complex.mul_re]

lemma norm_g_le_two {t : ℂ} (ht : 0 ≤ t.re) : ‖g t‖ ≤ 2 := by
  have h1 : ‖Complex.exp (-(2 * (π : ℂ) * t))‖ ≤ 1 := by
    rw [Complex.norm_exp, re_neg_two_pi_mul, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  unfold g
  calc ‖1 - Complex.exp (-(2 * (π : ℂ) * t))‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(2 * (π : ℂ) * t))‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

lemma g_ne_zero_of_re_pos {t : ℂ} (ht : 0 < t.re) : g t ≠ 0 := by
  have h1 : ‖Complex.exp (-(2 * (π : ℂ) * t))‖ < 1 := by
    rw [Complex.norm_exp, re_neg_two_pi_mul, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  unfold g
  intro h0
  have h2 : Complex.exp (-(2 * (π : ℂ) * t)) = 1 := by linear_combination -h0
  rw [h2, norm_one] at h1
  exact lt_irrefl _ h1

lemma differentiable_g : Differentiable ℂ g := by
  unfold g
  fun_prop

/-! ## The growth bound -/

lemma near_pole_aux {Gn T U V μ : ℝ} (hG : Gn ≤ 4 * π * U) (hU : 0 ≤ U) (hV : μ ≤ V)
    (hμ1 : 1 ≤ μ) (hμT : μ ≤ T + 1) (hT : 0 ≤ T) :
    Gn * T / (U * V) ≤ 512 * (T + 1) ^ 3 / μ ^ 2 := by
  have hT1 : 0 ≤ T + 1 := by linarith
  have hRHS : 0 ≤ 512 * (T + 1) ^ 3 / μ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT1 3)) (sq_nonneg μ)
  rcases hU.eq_or_lt with hU0 | hUpos
  · rw [← hU0, zero_mul, div_zero]
    exact hRHS
  · have hVpos : 0 < V := by linarith
    have hμpos : 0 < μ := by linarith
    rw [div_le_div_iff₀ (mul_pos hUpos hVpos) (pow_pos hμpos 2)]
    have hpi := Real.pi_lt_four
    have hX : 0 ≤ U * T * μ ^ 2 := by positivity
    have h1 : Gn * T * μ ^ 2 ≤ 4 * π * U * T * μ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hG (mul_nonneg hT (sq_nonneg μ))
      linarith
    have h2 : 4 * π * U * T * μ ^ 2 ≤ 16 * U * T * μ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hpi.le hX
      linarith
    have e1 : T * μ * μ ≤ (T + 1) * (T + 1) * V :=
      mul_le_mul (mul_le_mul (by linarith) hμT hμpos.le hT1) hV hμpos.le (mul_nonneg hT1 hT1)
    have h3 : 16 * U * T * μ ^ 2 ≤ 16 * U * ((T + 1) * (T + 1) * V) := by
      have := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 16 * U)
      nlinarith
    have h4 : 16 * U * ((T + 1) * (T + 1) * V) ≤ 512 * (T + 1) ^ 3 * (U * V) := by
      have h5 : (16 : ℝ) ≤ 512 * (T + 1) := by linarith
      have h6 : 0 ≤ U * V * (T + 1) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h5 h6
      nlinarith
    linarith

/-- The key per-term estimate on the closed right half-plane. -/
lemma term_bound {t : ℂ} (ht : 0 ≤ t.re) (n : ℕ) :
    ‖g t * t / (t ^ 2 + m n ^ 2)‖ ≤ 512 * (‖t‖ + 1) ^ 3 / ((n : ℝ) + 1) ^ 2 := by
  have hμ1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hgA : g (t - I * (((n : ℝ) + 1 : ℝ) : ℂ)) = g t := by
    rw [← m_eq]; exact g_sub_I_m t n
  have hgB : g (t + I * (((n : ℝ) + 1 : ℝ) : ℂ)) = g t := by
    rw [← m_eq]; exact g_add_I_m t n
  rw [m_eq, norm_div, norm_mul]
  generalize (n : ℝ) + 1 = μ at hμ1 hgA hgB ⊢
  have hIm : ‖I * (μ : ℂ)‖ = μ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hfac : t ^ 2 + (μ : ℂ) ^ 2 = (t - I * μ) * (t + I * μ) := by
    linear_combination (μ : ℂ) ^ 2 * I_sq
  have hnt := norm_nonneg t
  by_cases hA : ‖t - I * μ‖ < 1 / 8
  · -- near the pole `iμ`
    have hg : ‖g t‖ ≤ 4 * π * ‖t - I * μ‖ := by
      rw [← hgA]; exact norm_g_le_of_small hA.le
    have hV : μ ≤ ‖t + I * μ‖ := by
      have h2 := norm_sub_norm_le (2 * (I * (μ : ℂ))) (-(t - I * μ))
      have h3 : 2 * (I * (μ : ℂ)) - -(t - I * μ) = t + I * μ := by ring
      rw [h3, norm_neg, norm_mul, Complex.norm_two, hIm] at h2
      linarith
    have hμT : μ ≤ ‖t‖ + 1 := by
      have h2 := norm_sub_norm_le (I * (μ : ℂ)) (I * μ - t)
      have h3 : I * (μ : ℂ) - (I * μ - t) = t := by ring
      rw [h3, hIm, norm_sub_rev] at h2
      linarith
    rw [hfac, norm_mul]
    exact near_pole_aux hg (norm_nonneg _) hV hμ1 hμT hnt
  · by_cases hB : ‖t + I * μ‖ < 1 / 8
    · -- near the pole `-iμ`
      have hg : ‖g t‖ ≤ 4 * π * ‖t + I * μ‖ := by
        rw [← hgB]; exact norm_g_le_of_small hB.le
      have hV : μ ≤ ‖t - I * μ‖ := by
        have h2 := norm_sub_norm_le (2 * (I * (μ : ℂ))) (t + I * μ)
        have h3 : 2 * (I * (μ : ℂ)) - (t + I * μ) = -(t - I * μ) := by ring
        rw [h3, norm_neg, norm_mul, Complex.norm_two, hIm] at h2
        linarith
      have hμT : μ ≤ ‖t‖ + 1 := by
        have h2 := norm_sub_norm_le (I * (μ : ℂ)) (t + I * μ)
        have h3 : I * (μ : ℂ) - (t + I * μ) = -t := by ring
        rw [h3, hIm, norm_neg] at h2
        linarith
      rw [hfac, norm_mul, mul_comm ‖t - I * (μ : ℂ)‖]
      exact near_pole_aux hg (norm_nonneg _) hV hμ1 hμT hnt
    · -- away from both poles
      have hA' : 1 / 8 ≤ ‖t - I * μ‖ := not_lt.mp hA
      have hB' : 1 / 8 ≤ ‖t + I * μ‖ := not_lt.mp hB
      have hkey := key_lower hμ1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hA' hB'
      have hg2 := norm_g_le_two ht
      have hμpos : 0 < μ := by linarith
      have hNpos : 0 < ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by
        rcases (norm_nonneg (t ^ 2 + (μ : ℂ) ^ 2)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at hkey
          have : 0 < (1 / 8 : ℝ) ^ 2 * μ ^ 2 := by positivity
          linarith
        · exact h0
      rw [div_le_div_iff₀ hNpos (pow_pos hμpos 2)]
      have e1 : ‖g t‖ * ‖t‖ ≤ 2 * (‖t‖ + 1) :=
        mul_le_mul hg2 (by linarith) (norm_nonneg _) (by norm_num)
      have e2 : μ ^ 2 ≤ 256 * (‖t‖ + 1) ^ 2 * ‖t ^ 2 + (μ : ℂ) ^ 2‖ := by linarith
      have e3 := mul_le_mul_of_nonneg_right e1 (sq_nonneg μ)
      have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * (‖t‖ + 1))
      nlinarith

lemma gts_eq (a : ℕ → ℂ) (t : ℂ) :
    g t * t * s a t = ∑' n : ℕ, a n * (g t * t / (t ^ 2 + m n ^ 2)) := by
  unfold s
  rw [← tsum_mul_left]
  congr 1
  funext n
  ring

lemma norm_gts_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : 0 ≤ t.re) :
    ‖g t * t * s a t‖ ≤ 512 * (‖t‖ + 1) ^ 3 * (π ^ 2 / 6) := by
  rw [gts_eq]
  refine tsum_of_norm_bounded (hasSum_inv_sq.mul_left (512 * (‖t‖ + 1) ^ 3)) (fun n => ?_)
  rw [norm_mul]
  calc ‖a n‖ * ‖g t * t / (t ^ 2 + m n ^ 2)‖
      ≤ 1 * (512 * (‖t‖ + 1) ^ 3 / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul (ha n) (term_bound ht n) (norm_nonneg _) zero_le_one
    _ = 512 * (‖t‖ + 1) ^ 3 * (1 / ((n : ℝ) + 1) ^ 2) := by ring

lemma one_le_norm_add_one {t : ℂ} (ht : 0 ≤ t.re) : 1 ≤ ‖t + 1‖ := by
  have h := Complex.re_le_norm (t + 1)
  rw [Complex.add_re, Complex.one_re] at h
  linarith

lemma norm_add_one_bound {t : ℂ} (ht : 0 ≤ t.re) : ‖t‖ + 1 ≤ 3 * ‖t + 1‖ := by
  have h1 := one_le_norm_add_one ht
  have h2 := norm_sub_le (t + 1) 1
  rw [add_sub_cancel_right, norm_one] at h2
  linarith

lemma one_le_CG : 1 ≤ CG := by
  unfold CG
  nlinarith [Real.pi_gt_three]

/-- `G` is bounded on the closed right half-plane. -/
lemma norm_G_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {t : ℂ} (ht : 0 ≤ t.re) :
    ‖G a t‖ ≤ CG := by
  have h1 := one_le_norm_add_one ht
  have h2 := norm_add_one_bound ht
  have h3 := norm_gts_le a ha ht
  have h4 : (‖t‖ + 1) ^ 3 ≤ 27 * ‖t + 1‖ ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) h2 3
    linarith
  have h5 : 0 < ‖t + 1‖ ^ 3 := pow_pos (by linarith) 3
  have hpi : 0 ≤ π ^ 2 / 6 := by positivity
  unfold G CG
  rw [norm_div, norm_pow, div_le_iff₀ h5]
  calc ‖g t * t * s a t‖ ≤ 512 * (‖t‖ + 1) ^ 3 * (π ^ 2 / 6) := h3
    _ ≤ 512 * (27 * ‖t + 1‖ ^ 3) * (π ^ 2 / 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hpi
    _ = 512 * 27 * (π ^ 2 / 6) * ‖t + 1‖ ^ 3 := by ring

/-! ## Analyticity -/

lemma denom_ne_zero {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w ^ 2 + m n ^ 2 ≠ 0 := by
  have hfac : w ^ 2 + m n ^ 2 = (w - I * m n) * (w + I * m n) := by
    linear_combination (m n) ^ 2 * I_sq
  rw [hfac]
  apply mul_ne_zero
  · apply Complex.ne_zero_of_re_pos
    simpa [m] using hw
  · apply Complex.ne_zero_of_re_pos
    simpa [m] using hw

lemma lower_of_re {w : ℂ} {δ : ℝ} (n : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hw : δ ≤ w.re) :
    δ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 4 * (‖w‖ + 1) ^ 2 * ‖w ^ 2 + m n ^ 2‖ := by
  rw [m_eq]
  have hμ : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  apply key_lower hμ hδ0 hδ1
  · calc δ ≤ w.re := hw
      _ = (w - I * (((n : ℝ) + 1 : ℝ) : ℂ)).re := by simp
      _ ≤ ‖w - I * (((n : ℝ) + 1 : ℝ) : ℂ)‖ := Complex.re_le_norm _
  · calc δ ≤ w.re := hw
      _ = (w + I * (((n : ℝ) + 1 : ℝ) : ℂ)).re := by simp
      _ ≤ ‖w + I * (((n : ℝ) + 1 : ℝ) : ℂ)‖ := Complex.re_le_norm _

lemma differentiableOn_s (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) : DifferentiableOn ℂ (s a) RHP := by
  intro z hz
  have hzre : 0 < z.re := hz
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ z.re / 2 :=
    ⟨min 1 (z.re / 2), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hre_ball : ∀ w ∈ ball z δ, δ ≤ w.re := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at h1
    have h2 := neg_abs_le (w.re - z.re)
    linarith
  have hnorm_ball : ∀ w ∈ ball z δ, ‖w‖ ≤ ‖z‖ + 1 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le w z
    linarith
  set C₀ : ℝ := 4 * (‖z‖ + 2) ^ 2 / δ ^ 2 with hC₀
  have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ ball z δ →
      ‖a n / (w ^ 2 + m n ^ 2)‖ ≤ C₀ * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n w hw
    have hlow := lower_of_re n hδ0 hδ1 (hre_ball w hw)
    have hwn := hnorm_ball w hw
    have hμ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hX : 0 < δ ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    have hN : δ ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ 4 * (‖z‖ + 2) ^ 2 * ‖w ^ 2 + m n ^ 2‖ := by
      have h1 : (‖w‖ + 1) ^ 2 ≤ (‖z‖ + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (w ^ 2 + m n ^ 2))
      nlinarith
    have hNpos : 0 < ‖w ^ 2 + m n ^ 2‖ := by
      rcases (norm_nonneg (w ^ 2 + m n ^ 2)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hN
        linarith
      · exact h0
    rw [norm_div, hC₀, div_mul_div_comm, mul_one, div_le_div_iff₀ hNpos hX]
    have := mul_le_mul_of_nonneg_right (ha n) hX.le
    linarith
  have hdiff : DifferentiableOn ℂ (s a) (ball z δ) := by
    unfold s
    refine differentiableOn_tsum_of_summable_norm (summable_inv_sq.mul_left C₀) ?_ isOpen_ball
      hbd
    intro n
    have h1 : DifferentiableOn ℂ (fun w : ℂ => w ^ 2 + m n ^ 2) (ball z δ) := by fun_prop
    exact (differentiableOn_const (a n)).div h1
      (fun w hw => denom_ne_zero (lt_of_lt_of_le hδ0 (hre_ball w hw)) n)
  exact (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ0))).differentiableWithinAt

lemma differentiableOn_G (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) : DifferentiableOn ℂ (G a) RHP := by
  have hs := differentiableOn_s a ha
  have hg : DifferentiableOn ℂ g RHP := differentiable_g.differentiableOn
  have hnum : DifferentiableOn ℂ (fun t => g t * t * s a t) RHP :=
    (hg.mul differentiableOn_id).mul hs
  have hden : DifferentiableOn ℂ (fun t : ℂ => (t + 1) ^ 3) RHP := by fun_prop
  refine hnum.div hden ?_
  intro t ht
  have ht' : 0 < t.re := ht
  apply pow_ne_zero
  apply Complex.ne_zero_of_re_pos
  rw [Complex.add_re, Complex.one_re]
  linarith

lemma G_ne_zero {a : ℕ → ℂ} {x : ℝ} (hx : 0 < x) (hs : s a (x : ℂ) ≠ 0) :
    G a (x : ℂ) ≠ 0 := by
  unfold G
  have hxre : 0 < (x : ℂ).re := by simpa using hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hx1 : (x : ℂ) + 1 ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    rw [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (g_ne_zero_of_re_pos hxre) hx0) hs)
    (pow_ne_zero 3 hx1)

/-! ## No zeros near the origin when `‖a 0‖ = 1` -/

lemma norm_term_real_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (x : ℝ) (n : ℕ) :
    ‖a n / ((x : ℂ) ^ 2 + m n ^ 2)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hden : (x : ℂ) ^ 2 + m n ^ 2 = ((x ^ 2 + ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by simp [m]
  rw [norm_div, hden, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply div_le_div₀ zero_le_one (ha n) (by positivity)
  nlinarith [sq_nonneg x]

lemma s_ne_zero_of_small (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (ha0 : ‖a 0‖ = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : s a (x : ℂ) ≠ 0 := by
  have hden : ∀ n : ℕ, (x : ℂ) ^ 2 + m n ^ 2 = ((x ^ 2 + ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    intro n
    simp [m]
  have hpos : ∀ n : ℕ, 0 < x ^ 2 + ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hterm := norm_term_real_le a ha x
  have hsum : Summable (fun n : ℕ => a n / ((x : ℂ) ^ 2 + m n ^ 2)) :=
    Summable.of_norm_bounded summable_inv_sq hterm
  have hv1 : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) (π ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_inv_sq
    simpa using h
  have htail : ‖∑' n : ℕ, a (n + 1) / ((x : ℂ) ^ 2 + m (n + 1) ^ 2)‖ ≤ π ^ 2 / 6 - 1 :=
    tsum_of_norm_bounded hv1 (fun n => hterm (n + 1))
  have hsplit : s a (x : ℂ) = a 0 / ((x : ℂ) ^ 2 + m 0 ^ 2) +
      ∑' n : ℕ, a (n + 1) / ((x : ℂ) ^ 2 + m (n + 1) ^ 2) := hsum.tsum_eq_zero_add
  have hfirst : ‖a 0 / ((x : ℂ) ^ 2 + m 0 ^ 2)‖ = 1 / (x ^ 2 + 1) := by
    rw [norm_div, hden 0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos 0), ha0]
    norm_num
  have hlow : 4 / 5 ≤ 1 / (x ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul hx hx hx0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpi : π ^ 2 / 6 - 1 < 4 / 5 := by
    have h1 : π < 63 / 20 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
    have h2 := Real.pi_pos
    nlinarith
  intro h0
  rw [hsplit] at h0
  have h1 : a 0 / ((x : ℂ) ^ 2 + m 0 ^ 2) =
      -∑' n : ℕ, a (n + 1) / ((x : ℂ) ^ 2 + m (n + 1) ^ 2) :=
    eq_neg_of_add_eq_zero_left h0
  have h2 : ‖a 0 / ((x : ℂ) ^ 2 + m 0 ^ 2)‖ ≤ π ^ 2 / 6 - 1 := by
    rw [h1, norm_neg]
    exact htail
  linarith

/-! ## Jensen's formula and the Blaschke bound -/

lemma one_sub_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  rw [this, norm_one] at hw
  exact lt_irrefl _ hw

lemma re_phi_pos {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (phi τ w).re := by
  have h1 := one_sub_ne_zero_of_norm_lt hw
  have hN : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1
  have hw2 : w.re * w.re + w.im * w.im < 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    have h' : ‖w‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg w]
    nlinarith
  unfold phi
  rw [mul_div_assoc, Complex.re_ofReal_mul]
  apply mul_pos hτ
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ hN
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, zero_add, zero_sub]
  nlinarith

lemma phi_real {τ x : ℝ} (hτ : 0 < τ) (hx : τ < x) :
    phi τ (((x - τ) / (x + τ) : ℝ) : ℂ) = (x : ℂ) := by
  have h1 : x + τ ≠ 0 := by linarith
  have e1 : 1 + (x - τ) / (x + τ) = 2 * x / (x + τ) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  have e2 : 1 - (x - τ) / (x + τ) = 2 * τ / (x + τ) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  have e3 : τ * (1 + (x - τ) / (x + τ)) / (1 - (x - τ) / (x + τ)) = x := by
    rw [e1, e2, div_eq_iff (div_ne_zero (mul_pos two_pos hτ).ne' h1)]
    ring
  unfold phi
  exact_mod_cast e3

/-- The divisor of an analytic function is at least one at a zero of finite order. -/
lemma one_le_divisor {h : ℂ → ℂ} {U : Set ℂ} (hh : AnalyticOnNhd ℂ h U) {u : ℂ} (hu : u ∈ U)
    (hzero : h u = 0) (hfin : analyticOrderAt h u ≠ ⊤) :
    1 ≤ MeromorphicOn.divisor h U u := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hh hu]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  have hne : analyticOrderAt h u ≠ 0 := (hh u hu).analyticOrderAt_ne_zero.mpr hzero
  rw [← hk] at hne ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  omega

/-- By the identity theorem, a function analytic on the unit disk and nonzero at `0` has finite
order at every point of the disk. -/
lemma order_ne_top_of_ball {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1)) (h0 : h 0 ≠ 0)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : analyticOrderAt h u ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hu htop
  exact h0 (this (mem_ball_self one_pos))

/-- The lower half of Jensen's formula: zeros inside `closedBall 0 r` contribute
`log (r / ‖u‖)` each. -/
lemma jensen_lower {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (closedBall 0 r)) (h0 : h 0 ≠ 0) (W : Finset ℂ)
    (hW : ∀ u ∈ W, u ∈ closedBall (0 : ℂ) r ∧ u ≠ 0 ∧ h u = 0 ∧ analyticOrderAt h u ≠ ⊤) :
    ∑ u ∈ W, Real.log (r * ‖u‖⁻¹) ≤
      Real.circleAverage (fun w => Real.log ‖h w‖) 0 r - Real.log ‖h 0‖ := by
  have hr' : |r| = r := abs_of_pos hr
  have hh' : AnalyticOnNhd ℂ h (closedBall 0 |r|) := by rw [hr']; exact hh
  rw [hh'.circleAverage_log_norm h0, add_sub_cancel_right]
  set D := MeromorphicOn.divisor h (closedBall (0 : ℂ) |r|) with hD
  have hnn : ∀ u, 0 ≤ (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · apply mul_nonneg
      · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hh' u
      · rw [zero_sub, norm_neg]
        rcases (norm_nonneg u).eq_or_lt with hu0 | hu0
        · simp [← hu0]
        · apply Real.log_nonneg
          rw [mem_closedBall_zero_iff, hr'] at hu
          rw [← div_eq_mul_inv, le_div_iff₀ hu0, one_mul]
          exact hu
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hu]
      simp
  have hfin : (Function.support (fun u => (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹))).Finite := by
    apply (D.finiteSupport (isCompact_closedBall 0 |r|)).subset
    intro u hu
    have hu' : (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) ≠ 0 := hu
    show D u ≠ 0
    intro hDu
    apply hu'
    rw [hDu]
    simp
  have hsupp : Function.support (fun u => (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹)) ⊆
      ↑(hfin.toFinset ∪ W) := by
    intro u hu
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inl hu
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc ∑ u ∈ W, Real.log (r * ‖u‖⁻¹)
      ≤ ∑ u ∈ W, (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨hub, hu0, huz, hut⟩ := hW u hu
        rw [zero_sub, norm_neg]
        have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hlog : 0 ≤ Real.log (r * ‖u‖⁻¹) := by
          apply Real.log_nonneg
          rw [mem_closedBall_zero_iff] at hub
          rw [← div_eq_mul_inv, le_div_iff₀ hun, one_mul]
          exact hub
        have hD1 : (1 : ℝ) ≤ (D u : ℝ) := by
          have := one_le_divisor hh' (by rw [hr']; exact hub) huz hut
          exact_mod_cast this
        exact le_mul_of_one_le_left hlog hD1
    _ ≤ ∑ u ∈ hfin.toFinset ∪ W, (D u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun u _ _ => hnn u)

/-- **Blaschke bound.** If `f` is analytic and bounded by `C ≥ 1` on the right half-plane and
`f τ ≠ 0`, then its real zeros `x > τ` satisfy `∑ log ((x + τ) / (x - τ)) ≤ log (C / ‖f τ‖)`. -/
theorem blaschke_real_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RHP) {C τ : ℝ} (hC : 1 ≤ C)
    (hτ : 0 < τ) (hbound : ∀ t : ℂ, 0 < t.re → ‖f t‖ ≤ C)
    (hfτ : f (τ : ℂ) ≠ 0) (S : Finset ℝ) (hS : ∀ x ∈ S, τ < x ∧ f (x : ℂ) = 0) :
    ∑ x ∈ S, Real.log ((x + τ) / (x - τ)) ≤ Real.log (C / ‖f (τ : ℂ)‖) := by
  set h : ℂ → ℂ := fun w => f (phi τ w) with hh_def
  have hmaps : Set.MapsTo (phi τ) (ball (0 : ℂ) 1) RHP := by
    intro w hw
    exact re_phi_pos hτ (mem_ball_zero_iff.mp hw)
  have hphi_diff : DifferentiableOn ℂ (phi τ) (ball (0 : ℂ) 1) := by
    intro w hw
    have hw1 := one_sub_ne_zero_of_norm_lt (mem_ball_zero_iff.mp hw)
    have hc : DifferentiableAt ℂ (fun w : ℂ => (τ : ℂ) * (1 + w)) w := by fun_prop
    have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w := by fun_prop
    exact (hc.div hd hw1).differentiableWithinAt
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (hf.comp hphi_diff hmaps).analyticOnNhd isOpen_ball
  have hh0 : h 0 = f (τ : ℂ) := by simp [hh_def, phi]
  have hh0' : h 0 ≠ 0 := by rw [hh0]; exact hfτ
  have hCpos : 0 < C := by linarith
  set wx : ℝ → ℝ := fun x => (x - τ) / (x + τ) with hwx_def
  have hwx_pos : ∀ x ∈ S, 0 < wx x := fun x hx =>
    div_pos (by linarith [(hS x hx).1]) (by linarith [(hS x hx).1])
  have hwx_lt : ∀ x ∈ S, wx x < 1 := fun x hx =>
    (div_lt_one (by linarith [(hS x hx).1])).mpr (by linarith)
  have hinj : Set.InjOn (fun x : ℝ => ((wx x : ℝ) : ℂ)) S := by
    intro x hx y hy hxy
    have hxy' : wx x = wx y := Complex.ofReal_injective hxy
    simp only [hwx_def] at hxy'
    have hx0 : x + τ ≠ 0 := by linarith [(hS x hx).1]
    have hy0 : y + τ ≠ 0 := by linarith [(hS y hy).1]
    rw [div_eq_div_iff hx0 hy0] at hxy'
    have h2 : τ * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  -- the estimate at a fixed radius `r < 1`
  have key : ∀ r : ℝ, 0 < r → r < 1 → (∀ x ∈ S, wx x ≤ r) →
      ∑ x ∈ S, Real.log (r * (wx x)⁻¹) ≤ Real.log (C / ‖f (τ : ℂ)‖) := by
    intro r hr0 hr1 hrS
    have hhr : AnalyticOnNhd ℂ h (closedBall 0 r) := hh_an.mono (closedBall_subset_ball hr1)
    have havg : Real.circleAverage (fun w => Real.log ‖h w‖) 0 r ≤ Real.log C := by
      apply Real.circleAverage_mono_on_of_le_circle
      · apply MeromorphicOn.circleIntegrable_log_norm
        apply AnalyticOnNhd.meromorphicOn
        apply hhr.mono
        rw [abs_of_pos hr0]
        exact sphere_subset_closedBall
      · intro w hw
        rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
        have hbd : ‖h w‖ ≤ C := hbound _ (re_phi_pos hτ (by linarith))
        rcases (norm_nonneg (h w)).eq_or_lt with h0 | h0
        · rw [← h0, Real.log_zero]
          exact Real.log_nonneg hC
        · exact Real.log_le_log h0 hbd
    have hW : ∀ u ∈ S.image (fun x : ℝ => ((wx x : ℝ) : ℂ)),
        u ∈ closedBall (0 : ℂ) r ∧ u ≠ 0 ∧ h u = 0 ∧ analyticOrderAt h u ≠ ⊤ := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      have hnorm : ‖((wx x : ℝ) : ℂ)‖ = wx x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwx_pos x hx)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hnorm]
        exact hrS x hx
      · exact_mod_cast (hwx_pos x hx).ne'
      · show f (phi τ (((x - τ) / (x + τ) : ℝ) : ℂ)) = 0
        rw [phi_real hτ (hS x hx).1]
        exact (hS x hx).2
      · apply order_ne_top_of_ball hh_an hh0'
        rw [mem_ball_zero_iff, hnorm]
        exact hwx_lt x hx
    have hj := jensen_lower hr0 hhr hh0' _ hW
    rw [Finset.sum_image hinj] at hj
    have hnorms : ∀ x ∈ S, Real.log (r * ‖((wx x : ℝ) : ℂ)‖⁻¹) = Real.log (r * (wx x)⁻¹) := by
      intro x hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwx_pos x hx)]
    rw [Finset.sum_congr rfl hnorms, hh0] at hj
    rw [Real.log_div hCpos.ne' (norm_ne_zero_iff.mpr hfτ)]
    linarith
  -- let `r → 1`
  obtain ⟨r₀, hr₀1, hr₀S⟩ : ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ x ∈ S, wx x ≤ r₀ := by
    rcases S.eq_empty_or_nonempty with hSe | hSe
    · exact ⟨0, one_pos, fun x hx => by simp [hSe] at hx⟩
    · exact ⟨S.sup' hSe wx, (Finset.sup'_lt_iff hSe).mpr hwx_lt, fun x hx => Finset.le_sup' wx hx⟩
  have hlim : Tendsto (fun r : ℝ => Real.log (C / ‖f (τ : ℂ)‖) - (S.card : ℝ) * Real.log r)
      (𝓝[<] 1) (𝓝 (Real.log (C / ‖f (τ : ℂ)‖))) := by
    have h1 : Tendsto Real.log (𝓝 1) (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h1
    have h1' : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := h1.mono_left nhdsWithin_le_nhds
    have h2 := (h1'.const_mul (S.card : ℝ)).const_sub (Real.log (C / ‖f (τ : ℂ)‖))
    simpa using h2
  apply ge_of_tendsto hlim
  have hmem : Set.Ioo (max r₀ (1 / 2)) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt hr₀1 (by norm_num))
  filter_upwards [hmem] with r hr
  have hr0 : 0 < r := by
    have := le_max_right r₀ (1 / 2)
    linarith [hr.1]
  have hrS : ∀ x ∈ S, wx x ≤ r := fun x hx =>
    le_trans (hr₀S x hx) (le_trans (le_max_left _ _) hr.1.le)
  have hk := key r hr0 hr.2 hrS
  have hsplit : ∑ x ∈ S, Real.log (r * (wx x)⁻¹) =
      ∑ x ∈ S, (Real.log r + Real.log ((x + τ) / (x - τ))) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Real.log_mul hr0.ne' (inv_ne_zero (hwx_pos x hx).ne')]
    simp only [hwx_def, inv_div]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hk
  linarith

/-! ## From the Blaschke bound to `o(X)` -/

/-- `log (1/w) ≥ 1 - w` for `w = (x-τ)/(x+τ)`, and `1 - w = 2τ/(x+τ) ≥ τ/x`. -/
theorem div_le_log {τ x : ℝ} (hτ : 0 < τ) (hx : τ < x) :
    τ / x ≤ Real.log ((x + τ) / (x - τ)) := by
  have hxpos : 0 < x := by linarith
  have h1 : 0 < x - τ := by linarith
  have h2 : 0 < x + τ := by linarith
  have hq : 0 < (x + τ) / (x - τ) := div_pos h2 h1
  have hlog : 1 - (x - τ) / (x + τ) ≤ Real.log ((x + τ) / (x - τ)) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv, inv_div] at h
    linarith
  have h3 : τ / x ≤ 1 - (x - τ) / (x + τ) := by
    rw [one_sub_div h2.ne', div_le_div_iff₀ hxpos h2]
    nlinarith [mul_pos hτ h1]
  linarith

/-- The positive zeros satisfy `∑ 1/x < ∞` (for `‖a n‖ ≤ 1` and `‖a 0‖ = 1`). -/
theorem summable_inv_posZeros (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (ha0 : ‖a 0‖ = 1) :
    Summable (fun x : posZeros a => 1 / (x : ℝ)) := by
  have hgap : ∀ x ∈ posZeros a, 1 / 2 < x := by
    intro x hx
    by_contra hle
    exact s_ne_zero_of_small a ha ha0 hx.1.le (not_lt.mp hle) hx.2
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hGτ : G a ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    G_ne_zero hτ (s_ne_zero_of_small a ha ha0 hτ.le le_rfl)
  refine summable_of_sum_le (c := 2 * Real.log (CG / ‖G a ((1 / 2 : ℝ) : ℂ)‖))
    (fun x => (one_div_pos.mpr x.2.1).le) ?_
  intro u
  set S : Finset ℝ := u.map (Function.Embedding.subtype _) with hSdef
  have hS : ∀ x ∈ S, 1 / 2 < x ∧ G a (x : ℂ) = 0 := by
    intro x hx
    rw [hSdef, Finset.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    refine ⟨hgap y y.2, ?_⟩
    have hy : s a ((y : ℝ) : ℂ) = 0 := y.2.2
    simp [G, hy]
  have h1 := blaschke_real_zeros (differentiableOn_G a ha) one_le_CG hτ
    (fun t ht => norm_G_le a ha ht.le) hGτ S hS
  have h2 : ∑ x ∈ u, 1 / (x : ℝ) = ∑ x ∈ S, 1 / x := by
    rw [hSdef, Finset.sum_map]
    rfl
  have h3 : ∑ x ∈ S, 1 / x ≤ ∑ x ∈ S, 2 * Real.log ((x + 1 / 2) / (x - 1 / 2)) := by
    apply Finset.sum_le_sum
    intro x hx
    have := div_le_log hτ (hS x hx).1
    have e : 1 / x = 2 * (1 / 2 / x) := by ring
    rw [e]
    linarith
  rw [← Finset.mul_sum] at h3
  rw [h2]
  linarith

/-- A set of positive reals with `∑ 1/x < ∞` has `o(X)` elements up to `X`. -/
theorem ncard_isLittleO_of_summable {Z : Set ℝ} (hpos : ∀ x ∈ Z, 0 < x)
    (hsum : Summable (fun x : Z => 1 / (x : ℝ))) :
    (∀ X : ℝ, (Z ∩ Set.Iic X).Finite) ∧
      (fun X : ℝ => ((Z ∩ Set.Iic X).ncard : ℝ)) =o[atTop] (fun X : ℝ => X) := by
  set f : ℝ → ℝ := Z.indicator (fun x => 1 / x) with hf
  have hfs : Summable f :=
    (summable_subtype_iff_indicator (f := fun x : ℝ => 1 / x) (s := Z)).mp hsum
  have hkey : ∀ X : ℝ, ∀ z ∈ Z ∩ Set.Iic X, 1 ≤ X * f z := by
    intro X z hz
    have hz0 := hpos z hz.1
    rw [hf, Set.indicator_of_mem hz.1, mul_one_div, le_div_iff₀ hz0, one_mul]
    exact hz.2
  have hfin : ∀ X : ℝ, (Z ∩ Set.Iic X).Finite := by
    intro X
    rcases le_or_gt X 0 with hX | hX
    · apply Set.Finite.subset Set.finite_empty
      intro z hz
      have h1 := hpos z hz.1
      have h2 : z ≤ X := hz.2
      exfalso
      linarith
    · have hev := hfs.tendsto_cofinite_zero.eventually (Iio_mem_nhds (one_div_pos.mpr hX))
      rw [Filter.eventually_cofinite] at hev
      apply hev.subset
      intro z hz
      have h1 := hkey X z hz
      simp only [Set.mem_ofPred_eq, not_lt]
      rw [div_le_iff₀ hX]
      linarith
  refine ⟨hfin, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨s₀, hs₀⟩ :=
    summable_iff_vanishing.mp hfs (Set.Iio (c / 2)) (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (max 1 (2 * (s₀.card : ℝ) / c))] with X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hXs : 2 * (s₀.card : ℝ) / c ≤ X := le_trans (le_max_right _ _) hX
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hX0.le,
    Set.ncard_eq_toFinset_card _ (hfin X)]
  set T := (hfin X).toFinset with hT
  have h1 : (T.card : ℝ) ≤ (T \ s₀).card + s₀.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h2 : ((T \ s₀).card : ℝ) ≤ X * ∑ z ∈ T \ s₀, f z := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply Finset.sum_le_sum
    intro z hz
    have hzT : z ∈ T := (Finset.mem_sdiff.mp hz).1
    rw [hT, Set.Finite.mem_toFinset] at hzT
    exact hkey X z hzT
  have h3 : ∑ z ∈ T \ s₀, f z < c / 2 := hs₀ (T \ s₀) Finset.sdiff_disjoint
  have h4 : (s₀.card : ℝ) ≤ c / 2 * X := by
    rw [div_le_iff₀ hc] at hXs
    linarith
  have h5 : X * ∑ z ∈ T \ s₀, f z ≤ X * (c / 2) :=
    mul_le_mul_of_nonneg_left h3.le hX0.le
  linarith

/-- **Bober's problem.** For `a n ∈ {1, -1}`, the real zeros of `s` in `|t| < X` are finite in
number and number `o(X)`. -/
theorem bober (a : ℕ → ℂ) (ha : ∀ n, a n = 1 ∨ a n = -1) :
    (∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.Finite) ∧
      (fun X : ℝ => ({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℝ)) =o[atTop]
        (fun X : ℝ => X) := by
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := fun n => by rcases ha n with h | h <;> simp [h]
  have ha0 : ‖a 0‖ = 1 := by rcases ha 0 with h | h <;> simp [h]
  obtain ⟨hfin, hlo⟩ := ncard_isLittleO_of_summable (Z := posZeros a) (fun x hx => hx.1)
    (summable_inv_posZeros a ha1 ha0)
  have heven : ∀ t : ℝ, s a ((-t : ℝ) : ℂ) = s a (t : ℂ) := by
    intro t
    simp only [s, Complex.ofReal_neg, neg_sq]
  set Z := posZeros a with hZ
  have hsub : ∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0} ⊆
      ({0} ∪ (Z ∩ Set.Iic X)) ∪ (Neg.neg ⁻¹' (Z ∩ Set.Iic X)) := by
    intro X t ht
    obtain ⟨htX, hts⟩ := ht
    rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · refine Or.inr ?_
      show -t ∈ Z ∩ Set.Iic X
      refine ⟨⟨by linarith, ?_⟩, ?_⟩
      · show s a ((-t : ℝ) : ℂ) = 0
        rw [heven]
        exact hts
      · show -t ≤ X
        rw [abs_of_neg hneg] at htX
        linarith
    · exact Or.inl (Or.inl hzero)
    · refine Or.inl (Or.inr ⟨⟨hpos, hts⟩, ?_⟩)
      show t ≤ X
      rw [abs_of_pos hpos] at htX
      linarith
  have hfin2 : ∀ X : ℝ, (({0} ∪ (Z ∩ Set.Iic X)) ∪ (Neg.neg ⁻¹' (Z ∩ Set.Iic X))).Finite :=
    fun X => ((Set.finite_singleton 0).union (hfin X)).union
      ((hfin X).preimage neg_injective.injOn)
  have hfinE : ∀ X : ℝ, {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.Finite :=
    fun X => (hfin2 X).subset (hsub X)
  refine ⟨hfinE, ?_⟩
  have hbound : ∀ X : ℝ, ({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℝ) ≤
      1 + 2 * ((Z ∩ Set.Iic X).ncard : ℝ) := by
    intro X
    have h1 := Set.ncard_le_ncard (hsub X) (hfin2 X)
    have h2 := Set.ncard_union_le ({0} ∪ (Z ∩ Set.Iic X)) (Neg.neg ⁻¹' (Z ∩ Set.Iic X))
    have h3 := Set.ncard_union_le ({(0 : ℝ)} : Set ℝ) (Z ∩ Set.Iic X)
    have h4 : (Neg.neg ⁻¹' (Z ∩ Set.Iic X)).ncard = (Z ∩ Set.Iic X).ncard :=
      Set.ncard_preimage_of_injective_subset_range neg_injective
        (fun x _ => ⟨-x, neg_neg x⟩)
    rw [Set.ncard_singleton] at h3
    have h5 : {t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard ≤ 1 + 2 * (Z ∩ Set.Iic X).ncard := by
      omega
    exact_mod_cast h5
  have h1 : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun X : ℝ => X) :=
    isLittleO_const_id_atTop (1 : ℝ)
  have h2 := h1.add (hlo.const_mul_left 2)
  refine IsBigO.trans_isLittleO ?_ h2
  refine IsBigO.of_bound 1 (Eventually.of_forall fun X => ?_)
  show ‖(({t : ℝ | |t| < X ∧ s a (t : ℂ) = 0}.ncard : ℕ) : ℝ)‖ ≤
    1 * ‖(1 : ℝ) + 2 * ((Z ∩ Set.Iic X).ncard : ℝ)‖
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + 2 * ((Z ∩ Set.Iic X).ncard : ℝ) by positivity)]
  exact hbound X

/-- The real-series formulation of Problem 59, with convergence to zero expressed by `HasSum`. -/
theorem bober_real (a : ℕ → ℝ) (ha : ∀ n, a n = 1 ∨ a n = -1) :
    (fun X : ℝ => ({t : ℝ | -X < t ∧ t < X ∧
      HasSum (fun n : ℕ => a n / (t ^ 2 + ((n : ℝ) + 1) ^ 2)) 0}.ncard : ℝ)) =o[atTop]
      (fun X : ℝ => X) := by
  let ac : ℕ → ℂ := fun n => (a n : ℂ)
  have hac : ∀ n, ac n = 1 ∨ ac n = -1 := fun n => by
    rcases ha n with h | h <;> simp [ac, h]
  have hbound : ∀ n, ‖ac n‖ ≤ 1 := fun n => by rcases hac n with h | h <;> simp [h]
  have hz (t : ℝ) : HasSum (fun n : ℕ => a n / (t ^ 2 + ((n : ℝ) + 1) ^ 2)) 0 ↔
      s ac (t : ℂ) = 0 := by
    have hsum : Summable (fun n : ℕ => ac n / ((t : ℂ) ^ 2 + m n ^ 2)) :=
      Summable.of_norm_bounded summable_inv_sq (norm_term_real_le ac hbound t)
    rw [← Complex.hasSum_ofReal]
    simpa [ac, s, m] using hsum.hasSum_iff
  simpa only [abs_lt, and_assoc, hz] using (bober ac hac).2

end Bober

/-- info: 'Bober.bober' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bober.bober

/-- info: 'Bober.bober_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bober.bober_real
