import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourth displacement under harmonic trace, for finite weighted graphs.
Conductances are indexed by ordered pairs. D counts both orientations.
The only trace hypothesis is the weak harmonic boundary-value problem.
There is no stochastic assumption in the theorem. -/

namespace P51.Graph
open Finset
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι]
abbrev Weights (ι : Type*) := ι × ι → ℝ
abbrev FieldV (ι : Type*) := ι → ℝ

def D (C : Weights ι) (x y : FieldV ι) : ℝ :=
  ∑ e : ι × ι, C e * ((x e.1 - x e.2)*(y e.1 - y e.2))

def P (C : Weights ι) (v x : FieldV ι) : ℝ :=
  ∑ e : ι × ι, C e * ((v e.1 + v e.2)*(x e.1 - x e.2)^2)

def V (C : Weights ι) (x : FieldV ι) : ℝ :=
  ∑ e : ι × ι, C e * (x e.1 - x e.2)^4

def zeroOn (boundary : ι → Prop) (x : FieldV ι) : Prop :=
  ∀ i, boundary i → x i = 0

def Harm (C : Weights ι) (boundary : ι → Prop) (H : FieldV ι) : Prop :=
  ∀ v, zeroOn boundary v → D C v H = 0

def TraceOf (C T : Weights ι) (boundary : ι → Prop) : Prop :=
  ∀ x : FieldV ι, ∃ H : FieldV ι, (∀ i, boundary i → H i = x i) ∧
    Harm C boundary H ∧ ∀ z, D T z x = D C z H

def Budget (C : Weights ι) (boundary : ι → Prop) (f : FieldV ι) (F : ℝ) : Prop :=
  ∀ v, zeroOn boundary v → 2*P C v f ≤ D C v v + F

def sq (u : FieldV ι) : FieldV ι := fun i => u i ^ 2
def cube (u : FieldV ι) : FieldV ι := fun i => u i ^ 3
def prodV (u v : FieldV ι) : FieldV ι := fun i => u i * v i
def absV (v : FieldV ι) : FieldV ι := fun i => |v i|

theorem symmetry (C : Weights ι) (x y : FieldV ι) : D C x y = D C y x := by
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem subLeft (C : Weights ι) (x y z : FieldV ι) :
    D C (x-y) z = D C x z - D C y z := by
  simp only [D, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem subRight (C : Weights ι) (x y z : FieldV ι) :
    D C x (y-z) = D C x y - D C x z := by
  rw [symmetry, subLeft, symmetry C y x, symmetry C z x]

theorem scaleBudget (C : Weights ι) (b : ι → Prop) (f : FieldV ι) (F : ℝ)
    (bound : Budget C b f F) (v : FieldV ι) (hv : zeroOn b v)
    (k : ℝ) (hk : k ≠ 0) : 2*k*P C v f ≤ D C v v + k^2*F := by
  let z : FieldV ι := fun i => v i/k
  have hz : zeroOn b z := by
    intro i hi
    simp [z, hv i hi]
  have p : k*P C z f = P C v f := by
    simp only [P, z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← add_div]
    calc
      _ = C e * ((k * ((v e.1 + v e.2) / k)) * (f e.1 - f e.2)^2) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hk]
  have d : k^2*D C z z = D C v v := by
    simp only [D, z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← sub_div]
    calc
      _ = C e * ((k*((v e.1-v e.2)/k))*(k*((v e.1-v e.2)/k))) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hk]
  have aux := mul_le_mul_of_nonneg_left (bound z hz) (sq_nonneg k)
  rw [← p, ← d]
  linarith only [aux]

theorem cubeEdge (a b x : ℝ) :
    (a^2+b^2)*(a-b)^2 ≤ 3*((a^2+b^2)*x^2)+4*((a^3-b^3)*((a-b)-x)) := by
  have h : 0 ≤ a^2+a*b+b^2 := by
    linarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  linarith [sq_nonneg ((a+b)*(a-b)), sq_nonneg ((a-b)*x),
    mul_nonneg h (sq_nonneg (a-b-x))]

theorem cubeTest (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (u f : FieldV ι) :
    P C (sq u) u ≤ 3*P C (sq u) f + 4*(D C (cube u) u - D C (cube u) f) := by
  simp only [P, D, sq, cube, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  linarith only [mul_le_mul_of_nonneg_left
    (cubeEdge (u e.1) (u e.2) (f e.1-f e.2)) (hc e)]

theorem squareBound (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (u : FieldV ι) :
    D C (sq u) (sq u) ≤ 2*P C (sq u) u := by
  simp only [D, sq, P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  linarith only [mul_nonneg (hc e) (sq_nonneg ((u e.1-u e.2)^2))]

theorem fourthBound (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (u : FieldV ι) :
    V C u ≤ 2*P C (sq u) u := by
  simp only [V, sq, P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  linarith only [mul_nonneg (hc e) (sq_nonneg ((u e.1)^2-(u e.2)^2))]

theorem squareIdentity (C : Weights ι) (w u : FieldV ι) :
    P C w u = 2*D C (prodV w u) u - D C w (sq u) := by
  simp only [P, D, prodV, sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem prodEdge (a b c d x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    32*(2*((a*c-b*d)*x)-(a-b)*(c^2-d^2)) ≤
      16*((a+b)*(c-d)^2) + 16*((a+b)*x^2) + 2*(a-b)^2 +
      512*((c^2+d^2)*x^2) + 256*(c^2-d^2)^2 := by
  linarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (c-d-x)),
    sq_nonneg (a-b-16*(c+d)*x), sq_nonneg (a-b+16*(c^2-d^2)),
    sq_nonneg ((c-d)*x)]

theorem prodBound (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (u f w : FieldV ι)
    (hw : ∀ i, 0 ≤ w i) :
    32*(2*D C (prodV w u) f-D C w (sq u)) ≤
      16*P C w u + 16*P C w f + 2*D C w w +
      512*P C (sq u) f + 256*D C (sq u) (sq u) := by
  simp only [D, P, sq, prodV, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  linarith only [mul_le_mul_of_nonneg_left
    (prodEdge (w e.1) (w e.2) (u e.1) (u e.2) (f e.1-f e.2)
      (hw e.1) (hw e.2)) (hc e)]

theorem absCost (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (w : FieldV ι) :
    D C (absV w) (absV w) ≤ D C w w := by
  unfold D absV
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hc e)
  have h := le_abs_self (w e.1 * w e.2)
  rw [abs_mul] at h
  linarith only [h, sq_abs (w e.1), sq_abs (w e.2)]

theorem densityBound (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (w f u : FieldV ι) :
    P C w (f-u) ≤ 2*P C (absV w) f + 2*P C (absV w) u := by
  simp only [P, absV, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  let a := f e.1-f e.2
  let z := u e.1-u e.2
  have p := mul_nonneg (add_nonneg (abs_nonneg (w e.1)) (abs_nonneg (w e.2)))
    (sq_nonneg (a+z))
  have b := mul_le_mul_of_nonneg_right
    (add_le_add (le_abs_self (w e.1)) (le_abs_self (w e.2))) (sq_nonneg (a-z))
  dsimp only [a,z] at p b
  linarith only [mul_nonneg (hc e) p, mul_le_mul_of_nonneg_left b (hc e)]

theorem costOfLift (C : Weights ι) (hc : ∀ e, 0 ≤ C e)
    (b : ι → Prop) (f H : FieldV ι) (F : ℝ)
    (bound : Budget C b f F) (rest : ∀ i, b i → H i = f i)
    (harm : Harm C b H) :
    V C (f-H) ≤ 36*F ∧
    ∀ w, zeroOn b w → 2*P C w H ≤ D C w w + 3104*F := by
  let u := f-H
  have zero : zeroOn b u := by
    intro i hi
    simp [u, rest i hi]
  have cubeEq : D C (cube u) u = D C (cube u) f := by
    have zc : zeroOn b (cube u) := by
      intro i hi
      simp [cube, zero i hi]
    change D C (cube u) (f-H) = _
    rw [subRight, harm _ zc, sub_zero]
  have cub := cubeTest C hc u f
  have db := squareBound C hc u
  have zs : zeroOn b (sq u) := by
    intro i hi
    simp [sq, zero i hi]
  have budgetU := scaleBudget C b f F bound (sq u) zs 6 (by linarith)
  have B : P C (sq u) f ≤ 6*F := by linarith only [cub, cubeEq, db, budgetU]
  have E : D C (sq u) (sq u) ≤ 36*F := by linarith only [cub, cubeEq, db, B]
  constructor
  · change V C u ≤ _
    linarith only [fourthBound C hc u, cub, cubeEq, B]
  intro w zw
  let W := absV w
  have zW : zeroOn b W := by
    intro i hi
    simp [W, absV, zw i hi]
  have zp : zeroOn b (prodV W u) := by
    intro i hi
    simp [prodV, zero i hi]
  have prodEq : D C (prodV W u) u = D C (prodV W u) f := by
    change D C (prodV W u) (f-H) = _
    rw [subRight, harm _ zp, sub_zero]
  have prod := prodBound C hc u f W (fun i => abs_nonneg _)
  have S := squareIdentity C W u
  have S1 : 8*P C W u ≤ 8*P C W f + D C W W + 256*P C (sq u) f +
      128*D C (sq u) (sq u) := by
    linarith only [S, prod, prodEq]
  have budgetW := scaleBudget C b f F bound W zW 8 (by linarith)
  have density : P C w H ≤ 2*P C W f+2*P C W u := by
    have h := densityBound C hc w f u
    rw [show f-u = H by dsimp [u]; exact sub_sub_cancel f H] at h
    exact h
  have contraction : D C W W ≤ D C w w := absCost C hc w
  linarith only [density, S1, budgetW, B, E, contraction]

theorem powerIdentity (C : Weights ι) (x : FieldV ι) :
    V C x = 4*D C (cube x) x - 3*D C (sq x) (sq x) := by
  simp only [V, D, cube, sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem fourthSplit (C : Weights ι) (hc : ∀ e, 0 ≤ C e) (x h : FieldV ι) :
    V C h ≤ 8*V C x + 8*V C (x-h) := by
  have pair (a z : ℝ) : (a-z)^4 ≤ 8*a^4+8*z^4 := by
    have e : (a-z)^2 ≤ 2*(a^2+z^2) := by linarith [sq_nonneg (a+z)]
    linarith only [mul_self_le_mul_self (sq_nonneg (a-z)) e,
      sq_nonneg (a^2-z^2)]
  simp only [V, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have aux := pair (x e.1-x e.2) (x e.1-x e.2-(h e.1-h e.2))
  linarith only [mul_le_mul_of_nonneg_left aux (hc e)]

/-- Bound the actual fourth moment on the boundary graph. The trace is
specified solely by the Dirichlet problem for each boundary datum.
The budget is the dual energy of the original edge cost density. -/
theorem traceFourth (C T : Weights ι) (hc : ∀ e, 0 ≤ C e)
    (b : ι → Prop) (trace : TraceOf C T b)
    (f : FieldV ι) (F : ℝ) (bound : Budget C b f F) :
    V T f ≤ 8*V C f + 9600*F := by
  obtain ⟨H, rest, harm, lift⟩ := trace f
  obtain ⟨Z, restZ, harmZ, liftZ⟩ := trace (sq f)
  obtain ⟨cost, dens⟩ := costOfLift C hc b f H F bound rest harm
  have c1 : zeroOn b (cube f-cube H) := by
    intro i hi
    simp [cube, rest i hi]
  have c2 : zeroOn b (sq f-Z) := by
    intro i hi
    simp [restZ i hi]
  have id1 : D T (cube f) f = D C (cube H) H := by
    rw [lift]
    have h := harm _ c1
    rw [subLeft] at h
    exact sub_eq_zero.mp h
  have id2 : D T (sq f) (sq f) = D C Z Z := by
    rw [liftZ]
    have h := harmZ _ c2
    rw [subLeft] at h
    exact sub_eq_zero.mp h
  let w := Z-sq H
  have zw : zeroOn b w := by
    intro i hi
    simp [w, restZ i hi, sq, rest i hi]
  have zp : zeroOn b (prodV w H) := by
    intro i hi
    simp [prodV, zw i hi]
  have dh : P C w H = -D C w (sq H) := by
    rw [squareIdentity, harm _ zp, mul_zero, zero_sub]
  have dz : D C w Z = 0 := harmZ _ zw
  have eq1 : D C w w = D C w Z-D C w (sq H) :=
    subRight C w Z (sq H)
  have eq2 : D C w Z = D C Z Z - D C (sq H) Z :=
    subLeft C Z (sq H) Z
  have eq3 : D C w (sq H) = D C Z (sq H)-D C (sq H) (sq H) :=
    subLeft C Z (sq H) (sq H)
  have gap : D C (sq H) (sq H) ≤ D C Z Z + 3104*F := by
    linarith only [eq1, eq2, eq3, symmetry C Z (sq H), dh, dz, dens w zw]
  linarith only [powerIdentity T f, powerIdentity C H, id1, id2, gap,
    fourthSplit C hc f H, cost]

#print axioms traceFourth

def extend (h : ι → FieldV ι) (x : FieldV ι) : FieldV ι :=
  fun i => ∑ j, x j * h j i

noncomputable def response (C : Weights ι) (h : ι → FieldV ι) : Weights ι :=
  fun e => -(D C (h e.1) (h e.2))/2

theorem linearRight (C : Weights ι) (z : FieldV ι) (h : ι → FieldV ι)
    (x : FieldV ι) :
    D C z (extend h x) = ∑ i, x i * D C z (h i) := by
  simp only [D, extend, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem responsePair (C : Weights ι) (h : ι → FieldV ι)
    (rows : ∀ i, ∑ j, D C (h i) (h j) = 0)
    (z x : FieldV ι) :
    D (response C h) z x = D C (extend h z) (extend h x) := by
  let A := fun i j => D C (h i) (h j)
  have diagonal (y w : FieldV ι) :
      ∑ i, ∑ j, A i j * y i * w i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    simp [A, rows]
  have flip (y w : FieldV ι) :
      ∑ i, ∑ j, A i j * y j * w j = 0 := by
    rw [Finset.sum_comm, ← diagonal y w]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show A j i = A i j from symmetry _ _ _]
  have crossEq (y w : FieldV ι) :
      ∑ i, ∑ j, A i j * y i * w j = D C (extend h y) (extend h w) := by
    rw [symmetry, linearRight]
    apply Finset.sum_congr rfl
    intro i _
    rw [symmetry C, linearRight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [A]
    ring
  have main :
      2 * D (response C h) z x =
        (∑ i, ∑ j, A i j * z i * x j) + (∑ i, ∑ j, A i j * x i * z j)
        - (∑ i, ∑ j, A i j * z i * x i) - (∑ i, ∑ j, A i j * z j * x j) := by
    unfold D
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [response, A]
    ring
  rw [crossEq, crossEq, diagonal, flip, symmetry C (extend h x)] at main
  linarith only [main]

theorem ofBasis [DecidableEq ι] (C : Weights ι) (b : ι → Prop) (h : ι → FieldV ι)
    (rest : ∀ j i, b i → h j i = if j = i then 1 else 0)
    (harm : ∀ j, Harm C b (h j)) :
    TraceOf C (response C h) b := by
  have boundary (x : FieldV ι) (i : ι) (hi : b i) : extend h x i = x i := by
    simp [extend, fun j => rest j i hi]
  have rows (i : ι) : ∑ j, D C (h i) (h j) = 0 := by
    let o : FieldV ι := fun _ => 1
    have zero : zeroOn b (extend h o-o) := by
      intro j hj
      simp only [Pi.sub_apply, boundary o j hj, sub_self]
    have aux := harm i _ zero
    rw [subLeft, symmetry C (extend h o), linearRight] at aux
    have k : D C o (h i) = 0 := by simp [D, o]
    rw [k] at aux
    simpa [o] using aux
  intro x
  have hx : Harm C b (extend h x) := by
    intro v hv
    rw [linearRight]
    apply Finset.sum_eq_zero
    intro j _
    rw [harm j _ hv, mul_zero]
  refine ⟨extend h x, boundary x, hx, ?_⟩
  intro z
  have zero : zeroOn b (extend h z-z) := by
    intro i hi
    simp only [Pi.sub_apply, boundary z i hi, sub_self]
  have aux := hx _ zero
  rw [subLeft] at aux
  rw [responsePair C h rows, sub_eq_zero.mp aux]

theorem poissonBudget (C : Weights ι) (hc : ∀ e, 0 ≤ C e)
    (b : ι → Prop) (f w : FieldV ι)
    (solve : ∀ v, zeroOn b v → D C v w = P C v f) :
    Budget C b f (D C w w) := by
  intro v hv
  have aux : 0 ≤ D C (v-w) (v-w) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hc e) (mul_self_nonneg _)
  rw [subLeft, subRight, subRight, symmetry C w v, solve v hv] at aux
  linarith only [aux]

variable {X : Type*}

def channel (a : FieldV ι) (site : ι → X) (G : X → X → ℂ) : Weights ι :=
  fun e => a e.1 * a e.2 * Complex.normSq (G (site e.1) (site e.2))

/-- The diagonal of the response weights is immaterial. Conductances use
actual complex entries with repetitions of sites allowed. Only weak linear
equations for the harmonic measures and the cost potential are needed. -/
theorem scatteringFourth [DecidableEq ι] (a : FieldV ι) (ha : ∀ i, 0 ≤ a i)
    (site : ι → X) (G : X → X → ℂ)
    (b : ι → Prop) (h : ι → FieldV ι)
    (rest : ∀ j i, b i → h j i = if j = i then 1 else 0)
    (harm : ∀ j, Harm (channel a site G) b (h j))
    (f w : FieldV ι)
    (solve : ∀ v, zeroOn b v →
        D (channel a site G) v w = P (channel a site G) v f) :
    V (response (channel a site G) h) f ≤
      8*V (channel a site G) f + 9600*D (channel a site G) w w := by
  have hc : ∀ e, 0 ≤ channel a site G e := fun e =>
    mul_nonneg (mul_nonneg (ha _) (ha _)) (Complex.normSq_nonneg _)
  exact traceFourth _ _ hc b (ofBasis _ _ _ rest harm) _ _
    (poissonBudget _ hc _ _ _ solve)

#print axioms scatteringFourth

end P51.Graph
