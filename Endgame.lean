import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar endgame of linear-upper-bound.md, conditional on its differential inequality.
Use x = log(log(1/s)) / 1000. Then ds/dx = -1000 s exp(1000 x).
The extra exp(-x) on the right is the summable gain.
-/
namespace P51
open Real Set Filter

noncomputable def scale (x : ℝ) : ℝ := exp (-exp (1000 * x))

theorem scale_deriv (x : ℝ) :
    HasDerivAt scale (-1000 * scale x * exp (1000 * x)) x := by
  have h := ((((hasDerivAt_id' x).const_mul (1000 : ℝ)).exp).neg).exp
  unfold scale
  convert h using 1
  ring

/-- Scalar cancellation of the power of the logarithm against the scale derivative. -/
theorem derivative_cancellation (x K F d : ℝ)
    (bound : -(K * exp (-x) * F) ≤ d * (scale x * exp (1000 * x))) :
    d * (-1000 * scale x * exp (1000 * x)) ≤ 1000 * K * exp (-x) * F := by
  linarith

/-- A uniform large-x bound with a finite initial factor for the summable error.
    F(s) denotes 1+Y(s). The hypothesis is the derivative bound after multiplying
    both sides by the positive s log(1/s) and bounding s/(s+η) by 1. -/
theorem endgame (F d : ℝ → ℝ) (K a b : ℝ) (hK : 0 ≤ K) (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (d (scale x)) (scale x))
    (hpos : 0 ≤ F (scale b))
    (bound : ∀ x ∈ Ico a b,
      -(K * exp (-x) * F (scale x)) ≤ d (scale x) * (scale x * exp (1000 * x))) :
    F (scale b) ≤ exp (1000 * K * exp (-a)) * F (scale a) := by
  let w : ℝ → ℝ := fun x => exp (1000 * K * exp (-x))
  let f : ℝ → ℝ := fun x => w x * F (scale x)
  let df : ℝ → ℝ := fun x =>
    w x * (d (scale x) * (-1000 * scale x * exp (1000 * x))
           - 1000 * K * exp (-x) * F (scale x))
  have hd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x := by
    intro x hx
    have hw := (((hasDerivAt_id' x).neg.exp).const_mul (1000 * K)).exp
    have hy := (hF x hx).comp x (scale_deriv x)
    unfold f df w
    convert hw.mul hy using 1
    simp only [Function.comp_apply]
    ring
  have hc : ContinuousOn f (Icc a b) :=
    continuousOn_of_forall_continuousAt fun x hx => (hd x hx).continuousAt
  have he : ∀ x ∈ Ico a b, HasDerivWithinAt f (df x) (Ici x) x :=
    fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hneg : ∀ x ∈ Ico a b, df x ≤ 0 := by
    intro x hx
    have hg := derivative_cancellation x K (F (scale x)) (d (scale x)) (bound x hx)
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hg)
  have heq : f b ≤ f a := by
    exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ => f a)
      (B' := fun _ => 0) hc he le_rfl continuousOn_const
      (fun x _ => (hasDerivAt_const x (f a)).hasDerivWithinAt)
      hneg (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have hw : 1 ≤ w b := Real.one_le_exp (by positivity)
  exact le_trans (le_mul_of_one_le_left hpos hw) heq

/-- Include the endpoint s=0 for every continuous F satisfying the estimate. -/
theorem endgame_zero (F d : ℝ → ℝ) (K a : ℝ) (hK : 0 ≤ K) (hc : ContinuousAt F 0)
    (hF : ∀ x ≥ a, HasDerivAt F (d (scale x)) (scale x))
    (hpos : ∀ x ≥ a, 0 ≤ F (scale x))
    (bound : ∀ x ≥ a,
      -(K * exp (-x) * F (scale x)) ≤ d (scale x) * (scale x * exp (1000 * x))) :
    F 0 ≤ exp (1000 * K * exp (-a)) * F (scale a) := by
  have ht : Tendsto (fun x : ℝ => 1000 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hs : Tendsto scale atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp ht))
  refine le_of_tendsto (hc.tendsto.comp hs) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact endgame F d K a b hK hb (fun x hx => hF x hx.1) (hpos b hb)
    (fun x hx => bound x hx.1)

#print axioms endgame_zero

end P51
