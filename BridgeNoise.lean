import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Covariances of the Gaussian bridge on an arbitrary deterministic partition.
Work at one site, at a fixed entrance record.  The mask u tests the increments.
q is the variance of the hidden endpoint R. The auxiliary Y i have variances
v i. This file checks the pathwise decomposition and the bilinear covariance
identity, leaving conditional Gaussianity and measure theory as hypotheses.
-/
namespace P51.Bridge
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι]

lemma sum_over_common (f : ι → ℝ) (q : ℝ) :
    (∑ i, f i / q) = (∑ i, f i) / q := by
  simp_rw [div_eq_mul_inv]
  exact (sum_mul _ _ _).symm

def mean (q : ℝ) (v u : ι → ℝ) : ℝ := (∑ i, v i * u i) / q

def dx (q R : ℝ) (v Y : ι → ℝ) (i : ι) : ℝ :=
  Y i + (v i / q) * (R - ∑ j, Y j)

theorem endpoint (q R : ℝ) (v Y : ι → ℝ)
    (hq : 0 < q) (hv : ∑ i, v i = q) : ∑ i, dx q R v Y i = R := by
  unfold dx
  rw [sum_add_distrib, ← sum_mul, sum_over_common, hv, div_self hq.ne']
  ring

theorem test (q R : ℝ) (v Y u : ι → ℝ) :
    ∑ i, u i * dx q R v Y i =
    mean q v u * R + ∑ i, (u i - mean q v u) * Y i := by
  have step (i : ι) : u i * dx q R v Y i =
      u i * Y i + ((v i * u i) / q) * (R - ∑ j, Y j) := by
    unfold dx
    ring
  simp_rw [step, sub_mul]
  rw [sum_add_distrib, ← sum_mul, sum_over_common, sum_sub_distrib, ← mul_sum]
  unfold mean
  ring

theorem mean_times (q : ℝ) (hq : 0 < q) (v u : ι → ℝ) :
    ∑ i, v i * u i = q * mean q v u := by
  unfold mean
  exact (mul_div_cancel₀ _ hq.ne').symm

def gram (q : ℝ) (v u w : ι → ℝ) : ℝ :=
  q * mean q v u * mean q v w +
  ∑ i, v i * (u i - mean q v u) * (w i - mean q v w)

theorem covariance (q : ℝ) (v u w : ι → ℝ)
    (hq : 0 < q) (hv : ∑ i, v i = q) :
    gram q v u w = ∑ i, v i * u i * w i := by
  let c := mean q v u
  let d := mean q v w
  have step (i : ι) : v i * (u i - c) * (w i - d) =
      v i * u i * w i - v i * u i * d - v i * w i * c + v i * (c*d) := by ring
  change q * c * d + (∑ i, v i * (u i - c) * (w i - d)) = _
  simp_rw [step]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← sum_mul, ← sum_mul, ← sum_mul, hv, mean_times q hq v u, mean_times q hq v w]
  unfold c d
  ring

theorem disjoint (q : ℝ) (v u w : ι → ℝ)
    (hq : 0 < q) (hv : ∑ i, v i = q) (hd : ∀ i, u i * w i = 0) :
    gram q v u w = 0 := by
  rw [covariance q v u w hq hv]
  exact sum_eq_zero fun i _ => by rw [mul_assoc, hd, mul_zero]

/-- Covariance left over when only the physical endpoint is shared. -/
theorem shared_endpoint {κ : Type*} [Fintype κ] (q : ℝ)
    (v u : ι → ℝ) (v' w : κ → ℝ) (hq : 0 < q)
    (hu : 0 < ∑ i, v i * u i) (hw : 0 < ∑ j, v' j * w j) :
    0 < q * mean q v u * mean q v' w :=
  mul_pos (mul_pos hq (div_pos hu hq)) (div_pos hw hq)

#print axioms endpoint
#print axioms test
#print axioms covariance
#print axioms disjoint
#print axioms shared_endpoint

end
end P51.Bridge
