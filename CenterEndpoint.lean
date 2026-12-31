import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar end of the signed multiplier argument for the first free sweep.
a is the real part and R the modulus of b.  f is the real unsigned
multiplier.  The bounds on f come from the rotated real correlations.
The quantity den a R is the squared modulus of 4 - 3 b.
-/
namespace P51.Center
noncomputable section

def den (a R : ℝ) : ℝ := 16 - 24*a + 9*R^2

theorem denom_ge (a R : ℝ) (har : a ≤ R) (hr : R ≤ 1) :
    1 ≤ den a R := by
  unfold den
  nlinarith only [har, hr, sq_nonneg (1-R)]

theorem signed_disk (a R f e : ℝ) (hr : 0 ≤ R) (hu : R ≤ 1)
    (he : 0 ≤ e) (haf : a ≤ f) (hs : f + R ≤ 1 + e)
    (har : a ≤ R) : R^2 + 3*a/2 ≤ (1+e)^2 := by
  by_cases h : a ≤ 0
  · nlinarith only [sq_nonneg e, mul_nonneg (sub_nonneg.mpr hu) hr, hu, he, h]
  · have hn := not_le.mp h
    have hc : R^2 ≤ (1+e-a)^2 := by
      exact pow_le_pow_left₀ hr (by linarith only [haf, hs]) 2
    have h2 : a ≤ 1/2 + 2*e := by linarith only [hs,haf,har,he]
    nlinarith only [hc, mul_nonneg hn.le (sub_nonneg.mpr h2)]

theorem finite_endpoint (a R f e : ℝ) (hr : 0 ≤ R) (hu : R ≤ 1)
    (he : 0 ≤ e) (haf : a ≤ f) (hs : f + R ≤ 1 + e)
    (har : a ≤ R) :
    25 * R^2 ≤ den a R + 32*e + 16*e^2 := by
  unfold den
  linarith only [signed_disk a R f e hr hu he haf hs har]


theorem reset_margin (a R f e : ℝ) (hr : 0 ≤ R) (hu : R ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/1000) (haf : a ≤ f) (hs : f+R ≤ 1+e)
    (har : a ≤ R) :
    R^2 < (21/100 : ℝ)^2 * den a R := by
  have hh : e^2 ≤ (1/1000:ℝ)^2 := pow_le_pow_left₀ he he' 2
  linarith only [hh, he', denom_ge a R har hu, finite_endpoint a R f e hr hu he haf hs har]

theorem nested_counterexample :
    (1:ℝ)^2 / den (-1) 1 = (1/7:ℝ)^2 ∧
    (1/9:ℝ)^2 < (1:ℝ)^2 / den (-1) 1 := by
  norm_num [den]

#print axioms reset_margin
#print axioms nested_counterexample

end
end P51.Center
