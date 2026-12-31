import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dimension-free row estimate. Use V=K with weighted Ward for
the ordinary sweep, or V=GW restricted to the active sites with the
full channel weights for the last clock. -/
namespace P51.RowHS
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {ι μ : Type*} [Fintype ι] [Fintype μ]

def applyV (V : ι → μ → ℂ) (z : μ → ℂ) (i : ι) := ∑ j, V i j * z j
def adjV (V : ι → μ → ℂ) (v : ι → ℂ) (l : μ) :=
  ∑ j, (starRingEnd ℂ) (V j l) * v j
def norm2 (x : ι → ℂ) := ∑ i, ‖x i‖ ^ 2
def mass (a : ι → ℝ) (x : ι → ℂ) := ∑ i, (a i * ‖x i‖)^2
def gram (V : ι → μ → ℂ) (b : μ → ℝ) (i j : ι) :=
  ∑ l, (b l : ℂ) * V i l * (starRingEnd ℂ) (V j l)
def hilbert (a : ι → ℝ) (K : ι → ι → ℂ) :=
  ∑ i, ∑ j, (a i * ‖K i j‖ * a j)^2
def liftV (a : ι → ℝ) (x : ι → ℂ) (i : ι) :=
  (a i : ℂ)^2 * x i

theorem pair_CS (w z : μ → ℂ) :
    ‖∑ l, (starRingEnd ℂ) (w l) * z l‖^2 ≤ norm2 w * norm2 z := by
  have h : ‖∑ l, (starRingEnd ℂ) (w l) * z l‖ ≤ ∑ l, ‖w l‖ * ‖z l‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_mul, Complex.norm_conj, le_refl]
  rw [norm2, norm2]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem hs_CS (a : ι → ℝ) (x : ι → ℂ) (K : ι → ι → ℂ) :
    (∑ i, ∑ j, (a i * ‖K i j‖ * a j) * ((a i * ‖x i‖) * (a j * ‖x j‖)))^2 ≤
      hilbert a K * (mass a x)^2 := by
  let f := fun ij : ι × ι => a ij.1 * ‖K ij.1 ij.2‖ * a ij.2
  let g := fun ij : ι × ι => (a ij.1 * ‖x ij.1‖) * (a ij.2 * ‖x ij.2‖)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have gg : (∑ ij, g ij ^ 2) = (mass a x)^2 := by
    rw [Fintype.sum_prod_type, mass, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g]
    ring
  rw [gg, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

theorem inner_eq (V : ι → μ → ℂ) (v : ι → ℂ) (z : μ → ℂ) :
    (∑ l, (starRingEnd ℂ) (adjV V v l) * z l) =
    ∑ i, (starRingEnd ℂ) (v i) * applyV V z i := by
  simp only [adjV, applyV, map_sum, map_mul, starRingEnd_self_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem gram_eq (V : ι → μ → ℂ) (b : μ → ℝ) (v : ι → ℂ) :
    ((∑ l, b l * ‖adjV V v l‖^2 : ℝ) : ℂ) =
    ∑ i, ∑ j, (starRingEnd ℂ) (v i) * gram V b i j * v j := by
  have helper (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, helper, adjV, map_sum, map_mul, starRingEnd_self_apply,
    gram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem energy_CS (a : ι → ℝ) (V : ι → μ → ℂ) (z : μ → ℂ) :
    (mass a (applyV V z))^2 ≤
      norm2 (adjV V (liftV a (applyV V z))) * norm2 z := by
  let x := applyV V z
  have h := pair_CS (adjV V (liftV a x)) z
  rw [inner_eq] at h
  have hx : (∑ i, (starRingEnd ℂ) (liftV a x i) * x i) =
      (mass a x : ℂ) := by
    rw [mass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [liftV, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  change ‖∑ i, (starRingEnd ℂ) (liftV a x i) * x i‖ ^2 ≤ _ at h
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

theorem gram_upper (K : ι → ι → ℂ) (a : ι → ℝ) (x : ι → ℂ)
    (V : ι → μ → ℂ) (b : μ → ℝ) {c : ℝ} (hb : ∀ l, c ≤ b l)
    (hw : ∀ i j, ‖gram V b i j‖ ≤ ‖K i j‖) :
    c * norm2 (adjV V (liftV a x)) ≤
      ∑ i, ∑ j, (a i * ‖K i j‖ * a j) * ((a i * ‖x i‖) * (a j * ‖x j‖)) := by
  let v := liftV a x
  calc
    _ ≤ ∑ l, b l * ‖adjV V v l‖^2 := by
      rw [norm2, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hb l) (sq_nonneg _)
    _ ≤ ‖((∑ l, b l * ‖adjV V v l‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [gram_eq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw i j) (norm_nonneg _)) (norm_nonneg _)) ?_
      simp only [v,liftV,norm_mul,norm_pow,Complex.norm_real, Real.norm_eq_abs,sq_abs]
      exact le_of_eq (by ring)

/-- Weighted row inequality, usable also for rectangular channels.
Take a j = ‖K i j‖. Then hilbert a K is the cubic row sum of
the entrywise squared kernel for a symmetric K. -/
theorem weighted_row (K : ι → ι → ℂ) (a : ι → ℝ)
    (V : ι → μ → ℂ) (z : μ → ℂ) (b : μ → ℝ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ l, c ≤ b l) (hw : ∀ i j, ‖gram V b i j‖ ≤ ‖K i j‖) :
    (c * mass a (applyV V z))^2 ≤ hilbert a K * (norm2 z)^2 := by
  let x := applyV V z
  let m := mass a x
  let y := norm2 (adjV V (liftV a x))
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : 0 ≤ hilbert a K :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : m^2 ≤ y * norm2 z := energy_CS a V z
  have h2 : (c*y)^2 ≤ hilbert a K * m^2 :=
    le_trans (pow_le_pow_left₀ (mul_nonneg hc.le hy) (gram_upper K a x V b hb hw) 2)
      (hs_CS a x K)
  change (c * m)^2 ≤ _
  rcases hm.eq_or_lt with he|hpos
  · rw [← he, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg ht (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
  calc
    m^2 * (c*m)^2 = (c*m^2)^2 := by ring
    _ ≤ (c*(y*norm2 z))^2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h1 hc.le) 2
    _ = (c*y)^2*(norm2 z)^2 := by ring
    _ ≤ hilbert a K*m^2*(norm2 z)^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

#print axioms weighted_row

/-! Masked edge application for every real diagonal test f. -/
variable (K : ι → ι → ℂ) (d : ℝ) (p f : ι → ℝ) (χ : ι → ι → ℝ)

def rowZ (i j : ι) : ℂ :=
  ((χ i j * p j * (f i - f j) : ℝ) : ℂ) * (starRingEnd ℂ) (K i j)

def driver (i j k : ι) : ℝ :=
  -2 * d * Real.sqrt d * ((starRingEnd ℂ) (K i j) * K i k * K k j).re

def masked (i k : ι) : ℝ :=
  ∑ j, p i * p j * χ i j * driver K d i j k * (f i - f j)

def directed (i : ι) : ℝ :=
  ∑ j, p i * p j * ‖K i j‖^2 * (f i - f j)^2

theorem contract_mask (i k : ι) :
    masked K d p f χ i k =
    -2 * d * Real.sqrt d * p i * (K i k * applyV K (rowZ K p f χ i) k).re := by
  rw [masked, applyV, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [driver, rowZ, Complex.mul_re, Complex.mul_im,
     Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem rowZ_bound {P : ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ P)
    (hχ : ∀ i j, |χ i j| ≤ 1) (i : ι) :
    (p i)^2 * norm2 (rowZ K p f χ i) ≤ P^2 * directed K p f i := by
  simp only [norm2, directed, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hx : (χ i j)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hχ i j) 2
    simpa only [sq_abs, one_pow] using h
  have hp0 : 0 ≤ P := le_trans (hp i) (hp' i)
  have hpp : p i * p j ≤ P^2 := by
    rw [sq]
    exact mul_le_mul (hp' i) (hp' j) (hp j) hp0
  have hh : (χ i j)^2 * (p i * p j) ≤ P^2 := by
    exact le_trans (mul_le_of_le_one_left (mul_nonneg (hp i) (hp j)) hx) hpp
  have ha := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg ‖K i j‖))
      (sq_nonneg (f i - f j)))
  simp only [rowZ, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  linarith only [ha]

theorem mask_sq (hd : 0 ≤ d) (i k : ι) :
    (masked K d p f χ i k)^2 ≤ 4*d^3 * (p i)^2 *
      (‖K i k‖ * ‖applyV K (rowZ K p f χ i) k‖)^2 := by
  rw [contract_mask, mul_pow]
  have h : (-2 * d * Real.sqrt d * p i)^2 = 4*d^3*(p i)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd]
    ring
  rw [h, ← norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (K i k * applyV K (rowZ K p f χ i) k)) 2
  rw [sq_abs] at h1
  exact h1

theorem masked_bracket {P c R : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ P)
    (hχ : ∀ i j, |χ i j| ≤ 1) (hc : 0 < c) (hR : 0 ≤ R)
    (hb : ∀ i, c ≤ d * p i)
    (ward : ∀ i j, ‖gram K (fun l => d*p l) i j‖ ≤ ‖K i j‖)
    (cubic : ∀ i, hilbert (fun j => ‖K i j‖) K ≤ R^2) :
    c * (∑ k, ∑ i, (masked K d p f χ i k)^2) ≤
      4*d^2*R*P^2 * (d * ∑ i, directed K p f i) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_rhs => simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let a := fun j => ‖K i j‖
  let z := rowZ K p f χ i
  have n0 : 0 ≤ norm2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g : (c * mass a (applyV K z))^2 ≤ (R * norm2 z)^2 := by
    rw [mul_pow R]
    exact le_trans (weighted_row K a K z (fun l => d*p l) hc hb ward)
      (mul_le_mul_of_nonneg_right (cubic i) (sq_nonneg _))
  have g' : c * mass a (applyV K z) ≤ R * norm2 z := by
    by_contra! h
    have := mul_self_lt_mul_self (mul_nonneg hR n0) h
    linarith only [this,g]
  have zbd : (p i)^2 * norm2 z ≤ P^2 * directed K p f i :=
    rowZ_bound K p f χ hp hp' hχ i
  calc
    _ ≤ c * (4*d^3*(p i)^2 * mass a (applyV K z)) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mask_sq K d p f χ hd i k
    _ = 4*d^3*(p i)^2 * (c * mass a (applyV K z)) := by ring
    _ ≤ 4*d^3*(p i)^2 * (R * norm2 z) :=
      mul_le_mul_of_nonneg_left g' (by positivity)
    _ = 4*d^3*R * ((p i)^2 * norm2 z) := by ring
    _ ≤ 4*d^3*R * (P^2 * directed K p f i) :=
      mul_le_mul_of_nonneg_left zbd (by positivity)
    _ = _ := by ring

#print axioms masked_bracket

/-! Sharp power with a single cutoff and no dyadic layers. -/
def high (a : ι → ℝ) (t : ℝ) (i : ι) := if t < a i then a i else 0

theorem hs_high (a : ι → ℝ) {t H : ℝ} (ht : 0 < t) (hH : 0 ≤ H)
    (ha : (∑ i, (a i)^4) ≤ H) (hK : ∀ i, (∑ j, ‖K i j‖^4) ≤ H) :
    t^2 * hilbert (high a t) K ≤ H^2 := by
  let w := high a t
  have sw : (∑ j, (w j)^4) ≤ H := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ha
    dsimp [w, high]
    split
    · exact le_rfl
    · rw [zero_pow (by decide : (4:ℕ) ≠ 0)]
      positivity
  have cut : t^2 * (∑ i, (w i)^2) ≤ H := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ha
    dsimp [w, high]
    split
    · rename_i h
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht.le h.le 2) (sq_nonneg (a j))
      linarith only [hh]
    · rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      positivity
  have inner (i : ι) : (∑ j, ‖K i j‖^2 * (w j)^2) ≤ H := by
    have hh : 2 * (∑ j, ‖K i j‖^2 * (w j)^2) ≤
        (∑ j, ‖K i j‖^4) + (∑ j, (w j)^4) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      linarith only [sq_nonneg (‖K i j‖^2-(w j)^2)]
    linarith only [hh,hK i,sw]
  have hs : hilbert w K ≤ (∑ i, (w i)^2) * H := by
    rw [hilbert, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (inner i) (sq_nonneg (w i))
    rw [Finset.mul_sum] at h
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
    exact le_of_eq (by ring)
  calc
    _ ≤ t^2 * ((∑ i, (w i)^2) * H) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (t^2 * ∑ i, (w i)^2) * H := by ring
    _ ≤ _ := by
      rw [sq H]
      exact mul_le_mul_of_nonneg_right cut hH

theorem sharp_weighted_row (a : ι → ℝ) (V : ι → μ → ℂ) (z : μ → ℂ)
    (b : μ → ℝ) {c t H S : ℝ} (hc : 0 < c) (ht : 0 < t) (hH : 0 ≤ H)
    (ha0 : ∀ i, 0 ≤ a i) (ha : (∑ i, (a i)^4) ≤ H)
    (hb : ∀ l, c ≤ b l) (hw : ∀ i j, ‖gram V b i j‖ ≤ ‖K i j‖)
    (hK : ∀ i, (∑ j, ‖K i j‖^4) ≤ H)
    (hV : norm2 (applyV V z) ≤ S * norm2 z) :
    (c*t) * mass a (applyV V z) ≤ (c*t^3*S + H) * norm2 z := by
  let w := high a t
  let x := applyV V z
  have bound : mass a x ≤ t^2 * norm2 x + mass w x := by
    rw [mass, norm2, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp [w, high]
    split
    · exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · rename_i hi
      rw [zero_mul, sq (0:ℝ), zero_mul, add_zero, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ha0 i) (le_of_not_gt hi) 2) (sq_nonneg _)
  have tail : c*t*mass w x ≤ H * norm2 z := by
    have hs := hs_high K a ht hH ha hK
    have h := weighted_row K w V z b hc hb hw
    have hs2 : (c*t*mass w x)^2 ≤ (H*norm2 z)^2 := by
      calc
        _ = t^2 * (c*mass w x)^2 := by ring
        _ ≤ t^2 * (hilbert w K * (norm2 z)^2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = t^2 * hilbert w K * (norm2 z)^2 := by ring
        _ ≤ H^2 * (norm2 z)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = _ := by ring
    have n0 : 0 ≤ norm2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! hcon
    have hlt := mul_self_lt_mul_self (mul_nonneg hH n0) hcon
    linarith only [hs2,hlt]
  have low := mul_le_mul_of_nonneg_left hV (show 0 ≤ c*t^3 by positivity)
  have aux := mul_le_mul_of_nonneg_left bound (mul_nonneg hc.le ht.le)
  change c*t^3*norm2 x ≤ _ at low
  change c*t*mass a x ≤ _
  linarith only [aux,tail,low]

#print axioms sharp_weighted_row

theorem masked_neutral (hs : ∀ i j, K i j = K j i)
    (hχ : ∀ i j, χ i j = χ j i) (k : ι) :
    (∑ i, masked K d p f χ i k) = 0 := by
  let a := fun i j => p i * p j * χ i j * driver K d i j k * (f i-f j)
  have antisym (i j : ι) : a i j = -a j i := by
    have sym : driver K d i j k = driver K d j i k := by
      have eq : (starRingEnd ℂ) (K i j) * K i k * K k j =
          (starRingEnd ℂ) (K j i) * K j k * K k i := by
        rw [hs i j, hs i k, hs k j]
        ring
      rw [driver, driver, eq]
    dsimp [a]
    rw [sym, hχ i j]
    ring
  change (∑ i, ∑ j, a i j) = 0
  have he : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact antisym j i
  linarith only [he]

theorem one_norm_driver (hd : 0 ≤ d) (hp : ∀ i, 0 ≤ p i)
    {A : ℝ} (hcol : ∀ k, (∑ i, ‖K i k‖^2) ≤ A) (k : ι) :
    (∑ i, |masked K d p f χ i k|)^2 ≤
    A * ∑ i, 4*d^3 * (p i)^2 * ‖applyV K (rowZ K p f χ i) k‖^2 := by
  let v := fun i => 2 * d * Real.sqrt d * p i * ‖applyV K (rowZ K p f χ i) k‖
  have h1 (i : ι) : |masked K d p f χ i k| ≤ ‖K i k‖ * v i := by
    have hh := hp i
    have hs : (masked K d p f χ i k)^2 ≤ (‖K i k‖*v i)^2 := by
      refine le_trans (mask_sq K d p f χ hd i k) (le_of_eq ?_)
      dsimp [v]
      simp only [mul_pow, Real.sq_sqrt hd]
      ring
    have hp0 : 0 ≤ ‖K i k‖ * v i := by dsimp [v]; positivity
    apply le_of_not_gt
    intro hcon
    have hlt := mul_self_lt_mul_self hp0 hcon
    rw [← sq, ← sq, sq_abs] at hlt
    exact (not_lt_of_ge hs) hlt
  have h2 : (∑ i, (v i)^2) =
      ∑ i, 4*d^3 * (p i)^2 * ‖applyV K (rowZ K p f χ i) k‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v]
    rw [mul_pow (2*d*Real.sqrt d*p i), mul_pow (2*d*Real.sqrt d), mul_pow (2*d),
      Real.sq_sqrt hd]
    ring
  refine le_trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_le_sum fun i _ => h1 i) 2) ?_
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  rw [← h2]
  exact mul_le_mul_of_nonneg_right (hcol k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem one_norm_bracket {P A S : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ P)
    (hχ : ∀ i j, |χ i j| ≤ 1) (hcol : ∀ k, (∑ i, ‖K i k‖^2) ≤ A)
    (hop : ∀ z, norm2 (applyV K z) ≤ S * norm2 z) :
    (∑ k, (∑ i, |masked K d p f χ i k|)^2) ≤
      4*d^2*A*S*P^2 * (d * ∑ i, directed K p f i) := by
  refine le_trans (Finset.sum_le_sum fun k _ => one_norm_driver K d p f χ hd hp hcol k) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_rhs => simp only [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := rowZ K p f χ i
  have h1 := mul_le_mul_of_nonneg_left (hop z) (sq_nonneg (p i))
  have h2 := mul_le_mul_of_nonneg_left (rowZ_bound K p f χ hp hp' hχ i) hS
  have h3 : (p i)^2 * norm2 (applyV K z) ≤ S * (P^2 * directed K p f i) := by
    change S * ((p i)^2 * norm2 z) ≤ _ at h2
    linarith only [h1,h2]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ A * (4*d^3) by positivity)
  change A * (4*d^3*(p i)^2 * norm2 (applyV K z)) ≤ _
  linarith only [h]

/-- The preconditioner is only tested on neutral charges. The estimate
sums the squared transformed outputs for an arbitrary real input f. -/
theorem relative_bracket {P c R A S α β : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ P)
    (hχ : ∀ i j, |χ i j| ≤ 1) (hc : 0 < c) (hR : 0 ≤ R)
    (hb : ∀ i, c ≤ d * p i)
    (ward : ∀ i j, ‖gram K (fun l => d*p l) i j‖ ≤ ‖K i j‖)
    (cubic : ∀ i, hilbert (fun j => ‖K i j‖) K ≤ R^2)
    (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hcol : ∀ k, (∑ i, ‖K i k‖^2) ≤ A)
    (hop : ∀ z, norm2 (applyV K z) ≤ S * norm2 z)
    (hs : ∀ i j, K i j = K j i) (hχs : ∀ i j, χ i j = χ j i)
    (W : (ι → ℝ) → ι → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (inv : ∀ y, (∑ i, y i) = 0 →
      (∑ i, (W y i)^2) ≤ α * (∑ i, (y i)^2) + β * (∑ i, |y i|)^2) :
    c * (∑ k, ∑ i, (W (fun j => masked K d p f χ j k) i)^2) ≤
      4*d^2*P^2*(α*R+c*β*A*S)*(d * ∑ i, directed K p f i) := by
  have two := masked_bracket K d p f χ hd hp hp' hχ hc hR hb ward cubic
  have one := one_norm_bracket K d p f χ hd hA hS hp hp' hχ hcol hop
  have all := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    inv (fun j => masked K d p f χ j k) (masked_neutral K d p f χ hs hχs k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at all
  have h1 := mul_le_mul_of_nonneg_left all hc.le
  have h2 := mul_le_mul_of_nonneg_left two hα
  have h3 := mul_le_mul_of_nonneg_left one (mul_nonneg hc.le hβ)
  linarith only [h1,h2,h3]

#print axioms relative_bracket

end
end P51.RowHS
