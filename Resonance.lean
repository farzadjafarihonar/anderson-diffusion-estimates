import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Selected deterministic lemmas for linear-upper-bound.md.
These lemmas do not assert diffusion, a random matrix bound, or an integral bound.
-/

namespace P51

/-- Two points in a small-value slice satisfying the rank-one identity. -/
theorem slice_diameter (z z' g g' : ℂ) (h b : ℝ)
    (hid : z' - z = -(h : ℂ) * g * g')
    (hz : ‖z‖ ≤ b) (hz' : ‖z'‖ ≤ b)
    (hg : 1 / 12 ≤ ‖g‖) (hg' : 1 / 12 ≤ ‖g'‖) :
    |h| ≤ 288 * b := by
  have he := norm_sub_le z' z
  rw [hid, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at he
  have h₁ := mul_le_mul_of_nonneg_left hg (abs_nonneg h)
  have h₂ := mul_le_mul h₁ hg' (by norm_num) (mul_nonneg (abs_nonneg h) (norm_nonneg g))
  linarith

/-- Two by two principal minors of a complex symmetric matrix bound the off-diagonal. -/
theorem symmetric_minor (a b c : ℂ) (L : ℝ)
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hd : ‖a * b - c ^ 2‖ ≤ L ^ 2) :
    ‖c‖ ^ 2 ≤ 2 * L ^ 2 := by
  have h := norm_le_norm_add_norm_sub (a * b) (c ^ 2)
  rw [norm_pow, norm_mul] at h
  have hab := mul_le_mul ha hb (norm_nonneg b) (le_trans (norm_nonneg a) ha)
  linarith

/-- The exchange minor bounds a coefficient of the elimination matrix. -/
theorem exchange (a b c : ℂ) (L : ℝ) (hL : 0 < L)
    (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ 1 / L)
    (hminor : ‖a ^ 2 + b * c‖ ≤ 1) : ‖a‖ ^ 2 ≤ 2 := by
  have h := norm_sub_le (a ^ 2 + b * c) (b * c)
  rw [add_sub_cancel_right, norm_pow, norm_mul] at h
  have hbc := mul_le_mul hb hc (norm_nonneg c) hL.le
  rw [mul_one_div, div_self hL.ne'] at hbc
  linarith

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pairing opposite displacements controls the constant numerator even with cancellation. -/
theorem opposite_numerators (a b : E) :
    2 * ‖a‖ ^ 2 ≤ ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have h := norm_add_le (a + b) (a - b)
  rw [show a + b + (a - b) = (2 : ℂ) • a by rw [two_smul]; abel,
      norm_smul, Complex.norm_ofNat] at h
  have h₂ := pow_le_pow_left₀ (by positivity) h 2
  have h₃ := add_sq_le (a := ‖a + b‖) (b := ‖a - b‖)
  linarith

/-- Width control after shifting the second neighbor of the deleted pole.
    a is the absorption-weighted pole column and b the weighted deleted column. -/
theorem recentered_width (a b : E) (h d w : ℂ) (r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : ‖a‖ ^ 2 ≤ 2 * r ^ 490)
    (hb : ‖b‖ ^ 2 ≤ 1 / r ^ 375)
    (hh : ‖h‖ ≤ r ^ 435) (hd : 1 / 2 ≤ ‖d‖) (hw : ‖w‖ ≤ 2) :
    ‖a - (h * w / d) • b‖ ^ 2 ≤ 36 * r ^ 490 := by
  have hp : (0 : ℝ) < ‖d‖ := by linarith
  have hmul := mul_le_mul hh hw (norm_nonneg w) (by positivity)
  have hdiv : ‖h * w / d‖ ≤ 4 * r ^ 435 := by
    rw [norm_div, norm_mul, div_le_iff₀ hp]
    have hden := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * r ^ 435 by positivity)
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
  have hv : ‖(h * w / d) • b‖ ^ 2 ≤ 16 * r ^ 490 := by
    rw [norm_smul, mul_pow]
    refine le_trans (mul_le_mul hsq hb (sq_nonneg _) (sq_nonneg _)) ?_
    have heq : (4 * r ^ 435) ^ 2 * (1 / r ^ 375) = 16 * r ^ 495 := by
      rw [mul_one_div, div_eq_iff (by positivity : r ^ 375 ≠ 0)]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by decide)) (by norm_num)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a ((h * w / d) • b)) 2
  have hn := add_sq_le (a := ‖a‖) (b := ‖(h * w / d) • b‖)
  linarith

end

/-- Pointwise size of the weighted small-value integrand in the middle contour range.
    The two terms are the small event and its complement after averaging. -/
theorem middle_range (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 499 * (r ^ 500 * r ^ 3 + r ^ 504) ≤ 2 * r ^ 1002 := by
  have h : r ^ 1003 ≤ r ^ 1002 := pow_le_pow_of_le_one hr hr1 (by decide)
  rw [show r ^ 499 * (r ^ 500 * r ^ 3 + r ^ 504) = r ^ 1002 + r ^ 1003 by ring]
  linarith

section RankOne
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row and column inverse equations imply the rank-one resolvent identity.
    A is the initial site matrix. At the second point its kth diagonal changes by h. -/
theorem rank_one_entry (A G G' : ι → ι → ℂ) (i j k : ι) (h : ℂ)
    (left : ∀ l, ∑ m, G i m * A m l = if i = l then 1 else 0)
    (right : ∀ m, (∑ l, A m l * G' l j) + (if m = k then h * G' k j else 0) =
      if m = j then 1 else 0) :
    G' i j - G i j = -h * G i k * G' k j := by
  have aux : ∑ m, G i m * (∑ l, A m l * G' l j) = G' i j := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, left]
    simp
  have total : ∑ m, G i m * ((∑ l, A m l * G' l j) +
      (if m = k then h * G' k j else 0)) = G i j := by
    simp only [right]
    simp
  simp only [mul_add, Finset.sum_add_distrib, aux] at total
  simp at total
  rw [← total]
  ring

/-- Diameter estimate directly from finite inverse equations, without a pole-width assumption. -/
theorem inverse_slice (A G G' : ι → ι → ℂ) (x k : ι) (h b : ℝ)
    (left : ∀ l, ∑ m, G x m * A m l = if x = l then 1 else 0)
    (right : ∀ m, (∑ l, A m l * G' l x) + (if m = k then (h : ℂ) * G' k x else 0) =
      if m = x then 1 else 0)
    (hz : ‖G x x‖ ≤ b) (hz' : ‖G' x x‖ ≤ b)
    (hg : 1 / 12 ≤ ‖G x k‖) (hg' : 1 / 12 ≤ ‖G' k x‖) :
    |h| ≤ 288 * b :=
  slice_diameter _ _ _ _ h b (rank_one_entry A G G' x x k h left right) hz hz' hg hg'

end RankOne

#print axioms inverse_slice
#print axioms symmetric_minor
#print axioms exchange
#print axioms opposite_numerators
#print axioms recentered_width
#print axioms middle_range

end P51
