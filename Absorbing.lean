import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! Local algebra and expectation budgets for the absorbing completion.
No unformalized stochastic result is invoked in this file. -/
namespace P51.Absorbing
open Finset

/-- D=P*(1+L-F)*P. After stripping weights, its deterministic
Riccati drift has off-diagonal part F-F²+LF+FL. -/
theorem riccati {A : Type*} [Ring A] (L F : A) :
    (1+L-F)-(1+L-F)^2 =
       (F-F^2)+(L*F+F*L)-(L+L^2) := by
  noncomm_ring

/-- The extra diagonal absorption a gives row drift F a and the
Riccati row sum is F a minus the lag correction. -/
theorem killed_row {A : Type*} [Ring A] (L F a : A) :
    a-(1+L-F)*a + L*a = F*a := by
  noncomm_ring

/-- Commutator of the matrix contributing the error drift. -/
theorem error_commutator {A : Type*} [Ring A] (M D f : A) (hf : D*f=f*D) :
    f*(M*D*M)-(M*D*M)*f =
      (f*M-M*f)*D*M+M*D*(f*M-M*f) := by
  have he := congrArg (fun x : A => M*x*M) hf
  dsimp only at he
  calc
    _ = (f*M-M*f)*D*M+M*D*(f*M-M*f) +
          (M*(f*D)*M-M*(D*f)*M) := by noncomm_ring
    _ = _ := by rw [he]; simp

/-- Absorb the physical height on the stable rectangular columns. -/
theorem stable_bound (h cutoff z rhs : ℝ) (hz : 0 ≤ z)
    (small : 2*h ≤ cutoff)
    (rect : cutoff*z ≤ rhs+h*z) : cutoff*z ≤ 2*rhs := by
  linarith [mul_le_mul_of_nonneg_right small hz]

/-- Summing the one-channel Itô inequality. Here v_i is zero on
passive sites, and the negative square may have any real sign inside. -/
theorem energy_drift {ι : Type*} [Fintype ι]
    (v b M B u : ι → ℝ) (m C Q : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hm : 0 ≤ m) (hM : ∀ i, 0 ≤ M i)
    (rate : ∀ i, v i ≤ C*b i) (error : ∀ i, B i ≤ m*M i)
    (ward : ∑ i, b i*M i = Q/2) :
    ∑ i, (4*v i*B i-4*v i*(u i)^2) ≤ 2*C*m*Q := by
  have step (i : ι) :
      4*v i*B i-4*v i*(u i)^2 ≤ (4*C*m)*(b i*M i) := by
    have e := mul_le_mul_of_nonneg_left (error i) (hv i)
    have a := mul_le_mul_of_nonneg_right (rate i) (mul_nonneg hm (hM i))
    have z := mul_nonneg (hv i) (sq_nonneg (u i))
    linarith
  calc
    _ ≤ ∑ i, (4*C*m)*(b i*M i) := Finset.sum_le_sum (fun i _ => step i)
    _ = _ := by rw [← Finset.mul_sum, ward]; ring

/-- The successful expectation need not be divided by the probability
of success. The exceptional part uses only the deterministic cap. -/
theorem charge_failures {Ω : Type*} [Fintype Ω] (p val : Ω → ℝ)
    (ok : Ω → Prop) [DecidablePred ok] (cap main err : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ cap) (bound : ∀ i, ¬ok i → val i ≤ cap)
    (good : (∑ i, if ok i then p i*val i else 0) ≤ main)
    (bad : (∑ i, if ok i then 0 else p i) ≤ err) :
    ∑ i, p i*val i ≤ main+cap*err := by
  calc
    _ ≤ ∑ i, ((if ok i then p i*val i else 0) +
             cap*(if ok i then 0 else p i)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ok i
      · simp [h]
      · simp only [h, if_false, zero_add]
        rw [mul_comm cap]
        exact mul_le_mul_of_nonneg_left (bound i h) (hp i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add good (mul_le_mul_of_nonneg_left bad hc)

#print axioms riccati
#print axioms killed_row
#print axioms error_commutator
#print axioms stable_bound
#print axioms energy_drift
#print axioms charge_failures
end P51.Absorbing
