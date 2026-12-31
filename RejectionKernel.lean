import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A one-step replacement kernel for a rejected finite tile.
X includes the observed proposal and Y contains the hidden physical tail.
The record keeps BOTH the first proposal and its numerical replacement.
The integral version and the point at which the physical tail must still
be unobserved are in sampling.md.
-/

namespace P51.Proposal
open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable (p : X → ℝ) (ok : X → Prop) [DecidablePred ok]

def keep (x : X) : ℝ := if ok x then p x else 0
def mass : ℝ := ∑ x, keep p ok x
def accepted (z : X) : ℝ := keep p ok z / mass p ok
def transition (x z : X) : ℝ :=
  if ok x then (if z = x then 1 else 0) else accepted p ok z
def record (x z : X) : ℝ := p x * transition p ok x z
def joint (r : Y → ℝ) (x z : X) (y : Y) : ℝ :=
  record p ok x z * r y

omit [DecidableEq X] in
theorem accepted_total (ha : 0 < mass p ok) :
    (∑ z, accepted p ok z) = 1 := by
  simp only [accepted, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ ha.ne'

theorem record_nonneg (hp : ∀ x, 0 ≤ p x) (ha : 0 < mass p ok) (x z : X) :
    0 ≤ record p ok x z := by
  apply mul_nonneg (hp x)
  unfold transition
  split
  · split <;> simp
  · apply div_nonneg _ ha.le
    unfold keep
    split
    · exact hp z
    · exact le_rfl

theorem bad_never_installed (x z : X) (hz : ¬ ok z) : record p ok x z = 0 := by
  by_cases hx : ok x
  · have ne : z ≠ x := fun e => hz (e.symm ▸ hx)
    simp [record, transition, hx, ne]
  · simp [record, transition, hx, accepted, keep, hz]

omit [Fintype Y] in
theorem physical_law (ha : 0 < mass p ok) (r : Y → ℝ) (x : X) (y : Y) :
    (∑ z, joint p ok r x z y) = p x * r y := by
  have sm : (∑ z, transition p ok x z) = 1 := by
    by_cases hx : ok x
    · simp [transition, hx]
    · simpa only [transition, if_neg hx] using
        (show (∑ z, accepted p ok z) = 1 from accepted_total p ok ha)
  simp only [joint, record, ← Finset.sum_mul, ← Finset.mul_sum, sm, mul_one]

theorem numerical_law (hp : (∑ x, p x) = 1) (ha : 0 < mass p ok) (z : X) :
    (∑ x, record p ok x z) = accepted p ok z := by
  have one : ∀ x, record p ok x z =
      (if z = x then keep p ok z else 0) +
      (p x - keep p ok x) * accepted p ok z := by
    intro x
    by_cases he : z = x
    · subst x
      by_cases hz : ok z <;> simp [record, transition, keep, hz]
    · by_cases hx : ok x <;> simp [record, transition, keep, hx, he]
  simp_rw [one]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hp]
  have e : mass p ok * accepted p ok z = keep p ok z :=
    mul_div_cancel₀ _ ha.ne'
  have oneTerm : (∑ x, if z = x then keep p ok z else 0) = keep p ok z := by simp
  rw [oneTerm]
  change keep p ok z + (1 - mass p ok) * accepted p ok z = accepted p ok z
  linarith only [e]

theorem hidden_tail (r g : Y → ℝ) (W : X → X → ℝ) :
    (∑ x, ∑ z, ∑ y, joint p ok r x z y * W x z * g y) =
      (∑ x, ∑ z, record p ok x z * W x z) * (∑ y, r y * g y) := by
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  unfold joint
  ring

/-- The diagonal observable may depend on the retained first draw and the
replacement. The multiplier cannot depend on the unobserved variable. -/
theorem first_loss (r : Y → ℝ) (W : X → X → ℝ) (G : X → X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ha : 0 < mass p ok) (hw : ∀ x z, 0 ≤ W x z)
    (C : ℝ) (bound : ∀ x z, ∑ y, r y * G x z y ≤ C) :
    (∑ x, ∑ z, ∑ y, joint p ok r x z y * W x z * G x z y) ≤
      (∑ x, ∑ z, record p ok x z * W x z) * C := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro x _
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro z _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (bound x z)
    (mul_nonneg (record_nonneg p ok hp ha x z) (hw x z)))
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  unfold joint
  ring

#print axioms physical_law
#print axioms numerical_law
#print axioms bad_never_installed
#print axioms hidden_tail
#print axioms first_loss

end
end P51.Proposal
