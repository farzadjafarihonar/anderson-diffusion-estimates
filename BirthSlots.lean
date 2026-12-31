import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Comparison of ordered adaptive birth slots with independent Bernoulli slots.
The state records exactly which slots so far have produced a birth.  A history
of real-valued observations can be marginalized onto this finite state for a
fixed ordered list of distinct slots.  No independence of births is required.
-/

namespace P51.Slots
open Set
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*}

abbrev Score (ι : Type*) := Set ι → ℝ
abbrev Bias (ι : Type*) := ι → Set ι → ℝ

def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

def evaluate (prob : Bias ι) (f : Score ι) : List ι → Score ι
  | [], s => f s
  | i :: rest, s =>
      mix (prob i s) (evaluate prob f rest s) (evaluate prob f rest (insert i s))

def fixed (p : ι → ℝ) : Bias ι := fun i _ => p i

def ignores (i : ι) (f : Score ι) : Prop := ∀ s, f (insert i s) = f s

theorem mix_increasing {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hbd hp)

theorem mix_bias {p q a b : ℝ} (hp : p ≤ q) (hab : a ≤ b) :
    mix p a b ≤ mix q a b := by
  unfold mix
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hab)]

theorem evaluate_mono (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : Score ι) (hf : Monotone f) (l : List ι) :
    Monotone (evaluate (fixed p) f l) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    intro s t hst
    exact mix_increasing (hp i).1 (hp i).2 (ih hst) (ih (insert_subset_insert hst))

theorem dominate (q : Bias ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i s, 0 ≤ q i s ∧ q i s ≤ p i)
    (f : Score ι) (hf : Monotone f) (l : List ι) (s : Set ι) :
    evaluate q f l s ≤ evaluate (fixed p) f l s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons i l ih =>
    have step := mix_increasing (hq i s).1 ((hq i s).2.trans (hp i).2)
      (ih s) (ih (insert i s))
    exact step.trans (mix_bias (hq i s).2
      (evaluate_mono p hp f hf l (show s ⊆ insert i s from subset_insert i s)))

theorem evaluate_ignores (p : ι → ℝ) (i : ι) (f : Score ι)
    (hi : ignores i f) (l : List ι) :
    ignores i (evaluate (fixed p) f l) := by
  induction l with
  | nil => exact hi
  | cons j l ih =>
    intro s
    simp only [evaluate, fixed, ih s, Set.insert_comm j i s, ih (insert j s)]

/-- Disjoint support is expressed without enumerating the slot sets.
At each slot at least one of the two statistics is insensitive to that slot. -/
theorem disjoint_product (p : ι → ℝ) (f g : Score ι)
    (h : ∀ i, ignores i f ∨ ignores i g) (l : List ι) (s : Set ι) :
    evaluate (fixed p) (fun u => f u * g u) l s =
    evaluate (fixed p) f l s * evaluate (fixed p) g l s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [evaluate, ih, mix, fixed]
    rcases h i with hf | hg
    · have a := evaluate_ignores p i f hf l s
      rw [a]
      ring
    · have a := evaluate_ignores p i g hg l s
      rw [a]
      ring

theorem monotone_product (f g : Score ι) (hf : Monotone f) (hg : Monotone g)
    (hfn : ∀ s, 0 ≤ f s) (hgn : ∀ s, 0 ≤ g s) :
    Monotone (fun u => f u * g u) :=
  fun s t hst => mul_le_mul (hf hst) (hg hst) (hgn s) (hfn t)

theorem birth_pair (q : Bias ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i s, 0 ≤ q i s ∧ q i s ≤ p i)
    (f g : Score ι) (hf : Monotone f) (hg : Monotone g)
    (hfn : ∀ s, 0 ≤ f s) (hgn : ∀ s, 0 ≤ g s)
    (h : ∀ i, ignores i f ∨ ignores i g) (l : List ι) (s : Set ι) :
    evaluate q (fun u => f u * g u) l s ≤
      evaluate (fixed p) f l s * evaluate (fixed p) g l s :=
  (dominate q p hp hq _ (monotone_product f g hf hg hfn hgn) l s).trans_eq
    (disjoint_product p f g h l s)

def joint : List (Score ι) → Score ι
  | [], _ => 1
  | f :: rest, s => f s * joint rest s

def separate : List (Score ι) → Prop
  | [] => True
  | f :: rest => (∀ i, ignores i f ∨ ignores i (joint rest)) ∧ separate rest

theorem independent_joint (p : ι → ℝ) (l : List ι) (s : Set ι)
    (fs : List (Score ι)) (h : separate fs) :
    evaluate (fixed p) (joint fs) l s =
      (fs.map (fun f => evaluate (fixed p) f l s)).prod := by
  induction fs with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    clear h
    induction l generalizing s with
    | nil => rfl
    | cons i l ih =>
      rw [evaluate, ih s, ih (insert i s)]
      unfold mix
      ring
  | cons f rest ih =>
    change (∀ i, ignores i f ∨ ignores i (joint rest)) ∧ separate rest at h
    change evaluate (fixed p) (fun u => f u * joint rest u) l s = _
    rw [disjoint_product p f (joint rest) h.1, ih h.2, List.map_cons, List.prod_cons]

theorem birth_list (q : Bias ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i s, 0 ≤ q i s ∧ q i s ≤ p i)
    (fs : List (Score ι)) (h : separate fs) (hm : Monotone (joint fs))
    (l : List ι) (s : Set ι) :
    evaluate q (joint fs) l s ≤
      (fs.map (fun f => evaluate (fixed p) f l s)).prod :=
  (dominate q p hp hq _ hm l s).trans_eq (independent_joint p l s fs h)

#print axioms independent_joint
#print axioms birth_list

/-- Pointwise comparison for any adaptive law with valid transition probabilities. -/
theorem pointwise (q : Bias ι) (h : ∀ i s, 0 ≤ q i s ∧ q i s ≤ 1)
    (f g : Score ι) (hfg : ∀ u, f u ≤ g u) (l : List ι) (s : Set ι) :
    evaluate q f l s ≤ evaluate q g l s := by
  induction l generalizing s with
  | nil => exact hfg s
  | cons i l ih =>
    exact mix_increasing (h i s).1 (h i s).2 (ih s) (ih (insert i s))

theorem expectation_sum {α : Type*} [Fintype α] (q : Bias ι)
    (f : α → Score ι) (l : List ι) (s : Set ι) :
    evaluate q (fun u => ∑ a, f a u) l s = ∑ a, evaluate q (f a) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [evaluate, ih, mix, Finset.mul_sum, Finset.sum_add_distrib]

/-- Each label indexes an alternative witness list. Events within a list have
disjoint supports. There is no disjointness assumption across lists.
The majorized score need not itself be monotone. -/
theorem witness_bound {α : Type*} [Fintype α]
    (q : Bias ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i s, 0 ≤ q i s ∧ q i s ≤ p i)
    (w : α → List (Score ι)) (h : ∀ a, separate (w a))
    (hm : ∀ a, Monotone (joint (w a)))
    (f : Score ι) (cover : ∀ u, f u ≤ ∑ a, joint (w a) u)
    (l : List ι) (s : Set ι) :
    evaluate q f l s ≤
      ∑ a, ((w a).map (fun g => evaluate (fixed p) g l s)).prod := by
  have hq1 : ∀ i u, 0 ≤ q i u ∧ q i u ≤ 1 :=
    fun i u => ⟨(hq i u).1, (hq i u).2.trans (hp i).2⟩
  refine (pointwise q hq1 f (fun u => ∑ a, joint (w a) u) cover l s).trans ?_
  rw [expectation_sum q (fun a => joint (w a)) l s]
  exact Finset.sum_le_sum (fun a _ => birth_list q p hp hq (w a) (h a) (hm a) l s)

#print axioms witness_bound

def marked (i : ι) (s : Set ι) : ℝ := by
  classical
  exact if i ∈ s then 1 else 0

theorem marked_mono (i : ι) : Monotone (marked i) := by
  classical
  intro s t hst
  unfold marked
  split_ifs with hs ht
  · exact le_rfl
  · exact False.elim (ht (hst hs))
  · exact zero_le_one
  · exact le_rfl

theorem marked_fixed (i : ι) (p : ι → ℝ)
    (l : List ι) (hn : l.Nodup) (s : Set ι) (hs : i ∉ s) (hi : i ∈ l) :
    evaluate (fixed p) (marked i) l s = p i := by
  classical
  have none : ∀ (ll : List ι), i ∉ ll → ∀ u, evaluate (fixed p) (marked i) ll u = marked i u := by
    intro ll
    induction ll with
    | nil => intro _ _; rfl
    | cons j ll ih =>
      intro h u
      rw [List.mem_cons, not_or] at h
      rw [evaluate, ih h.2, ih h.2]
      simp only [marked, mem_insert_iff, h.1, false_or, mix]
      ring
  induction l generalizing s with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.mem_cons] at hi
    by_cases h : i = j
    · subst j
      rw [evaluate, none l hn.1, none l hn.1]
      simp [marked, hs, mix, fixed]
    · have h' := hi.resolve_left h
      rw [evaluate, ih hn.2 s hs h', ih hn.2 (insert j s) (by simp [h, hs]) h']
      unfold mix
      ring

#print axioms marked_fixed

#print axioms dominate
#print axioms disjoint_product
#print axioms birth_pair

end
end P51.Slots
