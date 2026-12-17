module

public import StatMech.Ising.CutFlip
public import StatMech.Ising.Nishimori
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem 2 of *Exponential and extremal Nishimori comparisons for binary
Ising disorder*. Both comparisons include the sharp nonbridge criterion. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E I : Type*}

theorem Comparison.scale {n x y c : ℝ} {p : Prop} (h : Comparison n p x y) (hc : 0 < c) :
    Comparison n p (c * x) (c * y) where
  lower hn := mul_le_mul_of_nonneg_left (h.lower hn) hc.le
  upper hn := mul_le_mul_of_nonneg_left (h.upper hn) hc.le
  one hn := congrArg (c * ·) (h.one hn)
  strict_lower hn := (mul_lt_mul_iff_right₀ hc).trans (h.strict_lower hn)
  strict_upper hn := (mul_lt_mul_iff_right₀ hc).trans (h.strict_upper hn)

private def factor (β M : ℝ) := 1 + exp (-(β * M)) / exp (β * M)

private theorem paired_max {M : ℝ} (hm : 0 < M) (β : ℝ) :
    Paired β (fun x ↦ if |x| = M then 1 else 0)
      (fun x ↦ factor β M * (if x = M then 1 else 0)) := by
  intro x
  simp only [abs_neg]
  by_cases h : |x| = M
  · rcases (abs_eq hm.le).mp h with rfl | rfl
    · simp [abs_of_pos hm, show -x ≠ x by linarith, factor]
      field_simp
    · simp [abs_of_pos hm, show -M ≠ M by linarith, factor]
      field_simp
      ring
  have hr : x ≠ M := by rintro rfl; exact h (abs_of_pos hm)
  have hl : -x ≠ M := by
    intro he
    exact h (by rw [← abs_neg x, he, abs_of_pos hm])
  simp [h, hr, hl]

theorem cutEnergy_max {a : E → ℝ} (ha : ∀ e, 0 < a e) (C : Finset E) (y : E → Bool) :
    cutEnergy a C y = ∑ e ∈ C, a e ↔ ∀ e ∈ C, y e = false := by
  have h (e : E) (_ : e ∈ C) : a e * sign (y e) ≤ a e := by
    cases y e <;> simp [sign]
    linarith [ha e]
  rw [cutEnergy, sum_eq_sum_iff_of_le h]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases y e <;> simp [sign]
  linarith [ha e]

private theorem prod_test (s : Finset I) (P : I → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : ℝ) else 0) = if ∀ i ∈ s, P i then 1 else 0 := by
  by_cases h : ∀ i ∈ s, P i
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi ↦ ite_eq_left (h i hi)
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i, hi, hp⟩ := h
  exact prod_eq_zero hi (ite_eq_right hp)

/-- The absolute cut observable in the exponential comparison. -/
def psi (β ℓ x : ℝ) := cosh ((β + ℓ) * x) / cosh (β * x)

private theorem paired_exp (β ℓ : ℝ) :
    Paired β (fun x ↦ psi β ℓ |x|) (fun x ↦ exp (ℓ * x)) := by
  intro x
  have hc (r : ℝ) : cosh (r * |x|) = cosh (r * x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, mul_neg, cosh_neg]
  have hpair (u : ℝ) : exp u + exp (-u) = 2 * cosh u := by rw [cosh_eq]; ring
  simp only [abs_neg, psi, hc, mul_neg, ← exp_add, ← neg_add, ← add_mul, hpair]
  have := cosh_pos (β * x)
  field_simp

variable (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {β : ℝ} {a : E → ℝ} (A : I → Finset V) (s : Finset I)

/-- Simultaneous maximal absolute cut energy. -/
def aligned (a : E → ℝ) (y : E → Bool) : ℝ :=
  if ∀ i ∈ s, |cutEnergy a (G.cut (A i)) y| = ∑ e ∈ G.cut (A i), a e then 1 else 0

private theorem tilted_scale (β : ℝ) (a : E → ℝ) (n c : ℝ) (f : (E → Bool) → ℝ) :
    tilted G β a n (fun y ↦ c * f y) = c * tilted G β a n f := by
  have hw (J : E → Bool) := (spins G β a J).expect_smul c
    (fun σ ↦ f (satisfaction G J σ))
  simp only [smul_eq_mul] at hw
  simp only [tilted, hw, ← mul_div_assoc, mul_sum, mul_left_comm c]

private theorem tilted_alignment (ha : ∀ e, 0 < a e)
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (hne : ∀ i ∈ s, (G.cut (A i)).Nonempty) (β n : ℝ) :
    tilted G β a n (aligned G A s a) =
      (∏ i ∈ s, factor β (∑ e ∈ G.cut (A i), a e)) *
        tilted G β a n (allSatisfied (s.biUnion (fun i ↦ G.cut (A i)))) := by
  have he := cuts_transfer G a n A hd (fun i hi ↦ paired_max
    (sum_pos (fun e _ ↦ ha e) (hne i hi)) β)
  simp only [prod_mul_distrib, prod_test, cutEnergy_max ha] at he
  rw [← tilted_scale]
  refine he.trans ?_
  apply congrArg (tilted G β a n)
  funext y
  unfold allSatisfied
  have hi : (∀ i ∈ s, ∀ e ∈ G.cut (A i), y e = false) ↔
      ∀ e ∈ s.biUnion (fun i ↦ G.cut (A i)), y e = false := by
    constructor
    · intro h e hE
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp hE
      exact h i hi e he
    exact fun h i hi e he ↦ h e (mem_biUnion.mpr ⟨i, hi, he⟩)
  simp only [hi]

/-- An explicit right side in a comparison is the independent expectation at unit tilt. -/
theorem compare_independent (β : ℝ) (a : E → ℝ) (f : (E → Bool) → ℝ) {c : ℝ} {p : Prop}
    (h : ∀ n, Comparison n p (tilted G β a n f) c) (n : ℝ) :
    Comparison n p (tilted G β a n f) (independent β a f) := by
  rw [← tilted_one G, (h 1).one rfl]
  exact h n

/-- Simultaneous alignment on disjoint nonempty cuts, with strictness
exactly when their union contains a nonbridge away from unit tilt. -/
theorem alignment_comparison (hβ : 0 < β) (ha : ∀ e, 0 < a e)
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (hne : ∀ i ∈ s, (G.cut (A i)).Nonempty) (n : ℝ) :
    Comparison n (∃ e ∈ s.biUnion (fun i ↦ G.cut (A i)), nonbridge G e)
      (tilted G β a n (aligned G A s a)) (independent β a (aligned G A s a)) := by
  let F := s.biUnion (fun i ↦ G.cut (A i))
  let c := ∏ i ∈ s, factor β (∑ e ∈ G.cut (A i), a e)
  have hc : 0 < c := prod_pos fun _ _ ↦ by unfold factor; positivity
  refine compare_independent G β a _ (c := c * ∏ e ∈ F, (1 + tanh (β * a e)) / 2) ?_ n
  intro m
  rw [tilted_alignment G A s ha hd hne]
  exact (nishimori_comparisons G hβ ha m F (fun _ ↦ 0) (fun _ _ ↦ le_rfl)).1.scale hc

/-- Joint product of the hyperbolic cosine ratios at absolute cut energies. -/
def cutTest (β : ℝ) (a : E → ℝ) (t : I → ℝ) (y : E → Bool) : ℝ :=
  ∏ i ∈ s, psi β (t i) |cutEnergy a (G.cut (A i)) y|

/-- Joint exponential comparison after integrating out the cut orientations.
Only cuts with strictly positive test coefficient can witness strictness. -/
theorem cut_test_comparison (hβ : 0 < β) (ha : ∀ e, 0 < a e)
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (t : I → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (n : ℝ) :
    Comparison n (∃ i ∈ s, 0 < t i ∧ ∃ e ∈ G.cut (A i), nonbridge G e)
      (tilted G β a n (cutTest G A s β a t)) (independent β a (cutTest G A s β a t)) := by
  classical
  let F := s.biUnion (fun i ↦ G.cut (A i))
  let b := fun e ↦ ∑ i ∈ s, if e ∈ G.cut (A i) then t i * a e else 0
  have hb (i : I) (hi : i ∈ s) (e : E) (he : e ∈ G.cut (A i)) : b e = t i * a e := by
    unfold b
    rw [sum_eq_single_of_mem i hi, ite_eq_left he]
    intro j hj hji
    exact ite_eq_right (fun h ↦ disjoint_left.mp (hd hj hi hji) h he)
  have hn (e : E) (he : e ∈ F) : 0 ≤ b e := by
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    rw [hb i hi e he]
    exact mul_nonneg (ht i hi) (ha e).le
  have hstrict : (∃ e ∈ F, 0 < b e ∧ nonbridge G e) ↔
      ∃ i ∈ s, 0 < t i ∧ ∃ e ∈ G.cut (A i), nonbridge G e := by
    constructor
    · rintro ⟨e, he, hp, hnb⟩
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
      rw [hb i hi e he] at hp
      exact ⟨i, hi, pos_of_mul_pos_left hp (ha e).le, e, he, hnb⟩
    rintro ⟨i, hi, hp, e, he, hnb⟩
    exact ⟨e, mem_biUnion.mpr ⟨i, hi, he⟩, by rw [hb i hi e he]; exact mul_pos hp (ha e), hnb⟩
  rw [← hstrict]
  refine compare_independent G β a _
    (c := ∏ e ∈ F, cosh (β * a e + b e) / cosh (β * a e)) ?_ n
  intro m
  have he := cuts_transfer G a m A hd (fun i _ ↦ paired_exp β (t i))
  have heq : (fun y ↦ ∏ i ∈ s, exp (t i * cutEnergy a (G.cut (A i)) y)) =
      exponential F b := by
    funext y
    rw [← exp_sum, exponential, sum_biUnion hd]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [cutEnergy, mul_sum]
    exact sum_congr rfl fun e he ↦ by rw [hb i hi e he, mul_assoc]
  rw [heq] at he
  rw [show tilted G β a m (cutTest G A s β a t) = _ from he]
  exact (nishimori_comparisons G hβ ha m F b hn).2

end StatMech.Tilt
