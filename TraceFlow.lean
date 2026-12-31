import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! Local finite algebra of the minimized channel form. The Brownian comparison,
lattice estimates and analytic continuation are not formalized here. -/
namespace P51.TraceFlow
open Finset

/-- Exact second divided-difference term when eliminating the active variables.
R and S are the base and perturbed inverses, and X,Y are the two off-diagonal
input blocks. H,U,V are their perturbations, including the step length. -/
theorem schur_error {A : Type*} [Ring A] (R S X Y H U V : A)
    (left : R*H*S = R-S) (right : S*H*R = R-S) :
    (X+U)*S*(Y+V) - X*R*Y - (U*R*Y + X*R*V - X*R*H*R*Y)
      = (U-X*R*H)*S*(V-H*R*Y) := by
  have lu := congrArg (fun z : A => X*z*V) left
  have rv := congrArg (fun z : A => U*z*Y) right
  have cross := congrArg (fun z : A => X*z*H*R*Y) left
  have last := congrArg (fun z : A => X*z*Y) right
  dsimp only at lu rv cross last
  have hh : X*(R*H*S)*H*R*Y = X*R*H*R*Y - X*(R-S)*Y := by
    rw [cross, ← last]
    noncomm_ring
  calc
    _ = U*S*V - X*(R-S)*V - U*(R-S)*Y +
        (X*R*H*R*Y - X*(R-S)*Y) := by noncomm_ring
    _ = _ := by
      rw [← hh, ← lu, ← rv]
      noncomm_ring

/-- A stationary center minimizes the cost even at a passive copy. -/
theorem weighted_center {ι : Type*} (I : Finset ι) (w f : ι → ℝ)
    (a b : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (stat : ∑ i ∈ I, w i*(f i-a) = 0) :
    ∑ i ∈ I, w i*(f i-a)^2 ≤ ∑ i ∈ I, w i*(f i-b)^2 := by
  have id : (∑ i ∈ I, w i*(f i-b)^2) =
      (∑ i ∈ I, w i*(f i-a)^2) + 2*(a-b)*(∑ i ∈ I, w i*(f i-a)) +
      (∑ i ∈ I, w i)*(a-b)^2 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [id, stat, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg hw) (sq_nonneg _))

/-- The expected second additive cost of the active part of an excursion,
after the first-step recursion. G=(I-P)^-1 and w is the occupation row. -/
theorem occupation {A : Type*} [Ring A] (w P G b c : A)
    (res : G-P*G=1) :
    (w-w*P)*G*(b+b-c) = w*b+w*b-w*c := by
  have h : (w-w*P)*G=w := by
    calc
      _ = w*(G-P*G) := by noncomm_ring
      _ = _ := by rw [res, mul_one]
  rw [h]
  noncomm_ring

theorem fourth_increment (x z : ℝ) :
    (x+z)^4 ≤ x^4+4*x^3*z+8*x^2*z^2+3*z^4 := by
  linarith [sq_nonneg (x*z-z^2)]

theorem reversal (start finish forward reverse a b common : ℝ)
    (hf : forward=finish-start-a-common)
    (hr : reverse=start-finish-b-common) :
    2*(finish-start)=forward-reverse+a-b := by
  linarith

/-- Tail part of the bounded phase comparison, using an abstract squared chord. -/
theorem tail_charge (u chord R : ℝ) (h : 4*R ≤ |u|) (hR : 0 ≤ R)
    (hc : chord ≤ 4*R^2) :
    3*u^2/4 ≤ u^2-chord := by
  have hs : (4*R)^2 ≤ |u|^2 := by
    nlinarith [mul_nonneg (show 0 ≤ |u|-4*R by linarith)
      (show 0 ≤ |u|+4*R by positivity)]
  rw [sq_abs] at hs
  linarith

#print axioms schur_error
#print axioms weighted_center
#print axioms occupation
#print axioms fourth_increment
#print axioms reversal
#print axioms tail_charge
end P51.TraceFlow
