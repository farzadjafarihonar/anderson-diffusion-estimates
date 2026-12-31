import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local Gaussian sweep. All coordinates in the deterministic form below
are scaled: x=P f, z=P⁻¹ (neutral charge). The inverse estimate is a
quadratic inequality for every x and every z orthogonal to p.
No Gaussian evolution or row cubic estimate is assumed in that inequality. -/
namespace P51.Sweep
open Finset
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι]
abbrev Vec (ι : Type*) := ι → ℝ
abbrev Mat (ι : Type*) := ι → ι → ℝ
def pair (x y : Vec ι) := ∑ j, x j * y j
def norm2 (x : Vec ι) := ∑ j, (x j)^2
def act (F : Mat ι) (x : Vec ι) : Vec ι := fun i => pair (F i) x
def form (F : Mat ι) (ρ x : Vec ι) :=
  (∑ j, ρ j * x j ^ 2) - pair x (act F x)
def sharp (F : Mat ι) (ρ p : Vec ι) (δ : ℝ) (cost : Vec ι → ℝ) :=
  ∀ x z, pair p z = 0 →
    2 * pair x z ≤ form F ρ x + (1+δ) * norm2 z + cost z

noncomputable def center (p y : Vec ι) := pair p y / norm2 p
noncomputable def residual (p y : Vec ι) : Vec ι :=
  fun i => y i - center p y * p i

theorem norm2_nonneg (x : Vec ι) : 0 ≤ norm2 x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem orthogonal (p y : Vec ι) (hp : 0 < norm2 p) :
    pair p (residual p y) = 0 := by
  have ee : pair p (residual p y) = pair p y - center p y * norm2 p := by
    simp only [pair, residual, norm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ee, center, div_mul_cancel₀ _ (ne_of_gt hp), sub_self]

theorem norm_projection (p y : Vec ι) (hp : 0 < norm2 p) :
    norm2 (residual p y) = norm2 y - center p y ^ 2 * norm2 p ∧
    pair y (residual p y) = norm2 (residual p y) := by
  have h := orthogonal p y hp
  have h1 : norm2 y - center p y ^ 2 * norm2 p =
      norm2 (residual p y) + (2 * center p y) * pair p (residual p y) := by
    simp only [norm2, pair, residual, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : pair y (residual p y) =
      norm2 (residual p y) + center p y * pair p (residual p y) := by
    simp only [norm2, pair, residual, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, mul_zero, add_zero] at h1 h2
  exact ⟨h1.symm,h2⟩

/-- In particular, y=F i makes the left side (F³)ᵢᵢ for symmetric F. -/
theorem sharp_cubic (F : Mat ι) (ρ p y : Vec ι) (m δ : ℝ) (cost : Vec ι → ℝ)
    (hp : 0 < norm2 p) (hρ : ∀ i, ρ i ≤ 1 + m)
    (bound : sharp F ρ p δ cost) :
    pair y (act F y) ≤ (m+δ)*norm2 y +
      (1-δ)*center p y ^ 2 * norm2 p + cost (residual p y) := by
  obtain ⟨h1,h2⟩ := norm_projection p y hp
  have h3 := bound y (residual p y) (orthogonal p y hp)
  rw [h2, h1, form] at h3
  have h4 : (∑ j, ρ j * y j ^ 2) ≤ (1+m)*norm2 y := by
    rw [norm2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hρ j) (sq_nonneg _)
  linarith only [h3,h4]

def variance (y : Vec ι) (A : Mat ι) := ∑ k, (2 * pair y (A k)) ^ 2
def rowDrift (F : Mat ι) (y J : Vec ι) (A : Mat ι) :=
  2 * pair y (act F y) - 2*norm2 y + 2 * pair y J + ∑ k, norm2 (A k)

theorem row_noise (F : Mat ι) (y : Vec ι) (A : Mat ι)
    (edges : ∀ j, (∑ k, (A k j)^2) ≤ 4 * y j * act F y j) :
    (∑ k, norm2 (A k)) ≤ 4 * pair y (act F y) ∧
    variance y A ≤ 16 * norm2 y * pair y (act F y) := by
  have h1 : (∑ k, norm2 (A k)) ≤ 4 * pair y (act F y) := by
    simp only [norm2, pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact edges j
  have h2 : variance y A ≤ 4 * norm2 y * (∑ k, norm2 (A k)) := by
    rw [variance, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have cs : (pair y (A k))^2 ≤ norm2 y * norm2 (A k) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    linarith only [cs]
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : (0:ℝ) ≤ 4)
      (norm2_nonneg y))
  exact ⟨h1, by linarith only [h2,h3]⟩

theorem row_bounds (F : Mat ι) (ρ p y J : Vec ι) (A : Mat ι) (m δ : ℝ)
    (cost : Vec ι → ℝ) (hp : 0 < norm2 p) (hρ : ∀ i, ρ i ≤ 1 + m)
    (bound : sharp F ρ p δ cost)
    (edges : ∀ j, (∑ k, (A k j)^2) ≤ 4 * y j * act F y j) :
    let b := (m+δ)*norm2 y + (1-δ)*center p y ^ 2 * norm2 p + cost (residual p y)
    rowDrift F y J A ≤ -2*norm2 y + 6*b + 2*pair y J ∧
    variance y A ≤ 16 * norm2 y * b := by
  dsimp only
  have h := sharp_cubic F ρ p y m δ cost hp hρ bound
  obtain ⟨h1,h2⟩ := row_noise F y A edges
  constructor
  · rw [rowDrift]
    linarith only [h1,h]
  · have hm := mul_le_mul_of_nonneg_left h
      (mul_nonneg (by linarith : (0:ℝ) ≤ 16) (norm2_nonneg y))
    exact le_trans h2 hm

#print axioms row_bounds

abbrev Kernel (ι : Type*) := ι → ι → ℂ

def intensity (K : Kernel ι) (d : ℝ) : Mat ι :=
  fun i j => d * Complex.normSq (K i j)

noncomputable def noise (K : Kernel ι) (d : ℝ) (i : ι) : Mat ι :=
  fun k j => -2 * d * Real.sqrt d * (star (K i j) * K i k * K k j).re

theorem single_edge (d : ℝ) (hd : 0 ≤ d) (a b c : ℂ) :
    (-2 * d * Real.sqrt d * (star a * b * c).re)^2 ≤
      4 * (d*Complex.normSq a) * ((d*Complex.normSq c)*(d*Complex.normSq b)) := by
  let w := star a * b * c
  have h : w.re^2 ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]
    linarith only [sq_nonneg w.im]
  calc
    _ = 4*d^2*(Real.sqrt d)^2*w.re^2 := by dsimp [w]; ring
    _ ≤ 4*d^2*(Real.sqrt d)^2*Complex.normSq w :=
      mul_le_mul_of_nonneg_left h
        (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
    _ = _ := by
      rw [Real.sq_sqrt hd]
      dsimp [w]
      rw [Complex.normSq_mul, Complex.normSq_mul]
      have hstar : Complex.normSq ((starRingEnd ℂ) a) = Complex.normSq a := by
        simp [Complex.normSq_apply]
      rw [hstar]
      ring

theorem actual_edges (K : Kernel ι) (hs : ∀ i j, K i j = K j i)
    (d : ℝ) (hd : 0 ≤ d) (i j : ι) :
    (∑ k, (noise K d i k j)^2) ≤
      4 * intensity K d i j * act (intensity K d) (intensity K d i) j := by
  rw [act, pair, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have aux := single_edge d hd (K i j) (K i k) (K k j)
  rw [hs k j] at aux
  unfold noise intensity
  rw [hs k j]
  exact aux

theorem gaussian_row_bounds (K : Kernel ι) (hs : ∀ i j, K i j = K j i)
    (d : ℝ) (hd : 0 ≤ d) (i : ι)
    (ρ p J : Vec ι) (m δ : ℝ) (cost : Vec ι → ℝ)
    (hp : 0 < norm2 p) (hρ : ∀ j, ρ j ≤ 1 + m)
    (bound : sharp (intensity K d) ρ p δ cost) :
    let F := intensity K d
    let y := F i
    let A := noise K d i
    let b := (m+δ)*norm2 y + (1-δ)*center p y ^ 2 * norm2 p + cost (residual p y)
    rowDrift F y J A ≤ -2*norm2 y + 6*b + 2*pair y J ∧
    variance y A ≤ 16 * norm2 y * b :=
  row_bounds _ _ _ _ _ _ _ _ _ hp hρ bound (actual_edges K hs d hd i)

#print axioms gaussian_row_bounds

end P51.Sweep
