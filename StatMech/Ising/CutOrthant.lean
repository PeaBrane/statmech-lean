module

public import StatMech.Ising.CutComparison
import Mathlib.Tactic.IntervalCases

/-! The small-cut case of Theorem 2. At most three unit edges leave just
two possible magnitudes, so a joint upper orthant is either impossible or
an alignment test on a subfamily. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tilt

variable {V E I : Type*}

theorem small_cut_magnitudes (C : Finset E) (hc : C.card ≤ 3) (y : E → Bool) :
    |cutEnergy (fun _ ↦ 1) C y| = ↑(C.card % 2) ∨
    |cutEnergy (fun _ ↦ 1) C y| = (C.card : ℝ) := by
  let k := (C.filter (fun e ↦ y e = true)).card
  have hk : k ≤ C.card := card_filter_le _ _
  have he : cutEnergy (fun _ ↦ 1) C y = C.card - 2 * (k : ℝ) := by
    have h (e : E) : sign (y e) = 1 - 2 * (if y e = true then 1 else 0) := by
      cases y e <;> norm_num [sign]
    simp only [cutEnergy, one_mul, h, sum_sub_distrib, ← mul_sum, ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one, k]
  rw [he]
  generalize C.card = m at hc hk ⊢
  interval_cases m <;> interval_cases k <;> norm_num

variable (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (A : I → Finset V) (s : Finset I) (t : I → ℝ)

/-- Indicator of a joint upper orthant of absolute unit-coupling cut energies. -/
def cutOrthant (y : E → Bool) : ℝ :=
  if ∀ i ∈ s, t i ≤ |cutEnergy (fun _ ↦ 1) (G.cut (A i)) y| then 1 else 0

/-- For feasible thresholds only those above the parity minimum are active. -/
theorem cut_orthant_comparison {β : ℝ} (hβ : 0 < β)
    (hd : (s : Set I).PairwiseDisjoint (fun i ↦ G.cut (A i)))
    (hne : ∀ i ∈ s, (G.cut (A i)).Nonempty)
    (hsize : ∀ i ∈ s, (G.cut (A i)).card ≤ 3) (n : ℝ) :
    let active := s.filter fun i ↦ ↑((G.cut (A i)).card % 2) < t i
    Comparison n ((∀ i ∈ s, t i ≤ (G.cut (A i)).card) ∧
      ∃ e ∈ active.biUnion (fun i ↦ G.cut (A i)), nonbridge G e)
      (tilted G β (fun _ ↦ 1) n (cutOrthant G A s t))
      (independent β (fun _ ↦ 1) (cutOrthant G A s t)) := by
  intro active
  have hlo (i : I) : (((G.cut (A i)).card % 2 : ℕ) : ℝ) ≤ (G.cut (A i)).card :=
    by exact_mod_cast Nat.mod_le _ _
  by_cases hp : ∀ i ∈ s, t i ≤ (G.cut (A i)).card
  · have he : cutOrthant G A s t = aligned G A active (fun _ ↦ 1) := by
      funext y
      unfold cutOrthant aligned
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hi : (∀ i ∈ s, t i ≤ |cutEnergy (fun _ ↦ 1) (G.cut (A i)) y|) ↔
          ∀ i ∈ active, |cutEnergy (fun _ ↦ 1) (G.cut (A i)) y| = (G.cut (A i)).card := by
        constructor
        · intro h i hi
          obtain ⟨his, ht⟩ := mem_filter.mp hi
          exact (small_cut_magnitudes _ (hsize i his) y).resolve_left
            (fun he ↦ ht.not_ge (he ▸ h i his))
        intro h i hi
        by_cases ht : ↑((G.cut (A i)).card % 2) < t i
        · rw [h i (mem_filter.mpr ⟨hi, ht⟩)]
          exact hp i hi
        rcases small_cut_magnitudes _ (hsize i hi) y with he | he
        · rw [he]; exact le_of_not_gt ht
        · rw [he]; exact hp i hi
      simp only [hi]
    rw [he, and_iff_right hp]
    exact alignment_comparison G A active hβ (fun _ ↦ zero_lt_one)
      (fun _ hi _ hj ↦ hd (mem_filter.mp hi).1 (mem_filter.mp hj).1)
      (fun i hi ↦ hne i (mem_filter.mp hi).1) n
  have hz : cutOrthant G A s t = fun _ ↦ 0 := by
    funext y
    apply ite_eq_right
    intro h
    apply hp
    intro i hi
    refine (h i hi).trans ?_
    rcases small_cut_magnitudes _ (hsize i hi) y with he | he
    · rw [he]; exact hlo i
    · exact he.le
  rw [hz]
  simp only [tilted, Weight.expect_const, independent, mul_zero, sum_const_zero, zero_div]
  constructor <;> simp [hp]

end StatMech.Tilt
