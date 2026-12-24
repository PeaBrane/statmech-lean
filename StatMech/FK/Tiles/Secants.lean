module

public import StatMech.FK.Tiles.Angles

/-!
# Secants of a lattice curve

The angles between the steps of a simple curve are the angles seen from its ends. This is the
argument of H. Hopf for the turning number, for sequences of lattice points.

* `sum_ang_open`, `sum_ang_closed`.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tiles

def nsq (z : ℤ × ℤ) : ℤ := dot z z

/-! ### Secants of a sequence of points -/

section Secants

variable {Q : ℕ → ℤ × ℤ}

theorem dot_pos {z w : ℤ × ℤ} (hz : 2 ≤ nsq z) (hw : 2 ≤ nsq w) (h : nsq (w - z) = 2) :
    0 < dot z w := by
  have : nsq (w - z) = nsq w - 2 * dot z w + nsq z := by
    simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub]; ring
  omega

/-- The sum of the angles seen from the point `i`. -/
def row (Q : ℕ → ℤ × ℤ) (i j : ℕ) : ℝ := ∑ k ∈ Ico (i + 1) j, ang (Q k - Q i) (Q (k + 1) - Q i)

theorem row_succ {i j : ℕ} (h : i + 1 ≤ j) :
    row Q i (j + 1) = row Q i j + ang (Q j - Q i) (Q (j + 1) - Q i) := by
  rw [row, sum_Ico_succ_top h, row]

theorem row_self (i : ℕ) : row Q i (i + 1) = 0 := by simp [row]

private theorem nsq_step {a b c : ℤ × ℤ} (h : nsq (b - a) = 2) :
    nsq (b - c - (a - c)) = 2 ∧ nsq (c - b - (c - a)) = 2 := by
  have e₁ : b - c - (a - c) = b - a := by abel
  have e₂ : c - b - (c - a) = -(b - a) := by abel
  rw [e₁, e₂]
  exact ⟨h, by rw [← h]; simp [nsq, dot]; ring⟩

theorem row_add {i j : ℕ} (hij : i + 2 ≤ j) (hs : ∀ k < j, nsq (Q (k + 1) - Q k) = 2)
    (h₀ : ∀ k, i < k → k ≤ j → 2 ≤ nsq (Q k - Q i))
    (h₁ : ∀ k, i + 1 < k → k ≤ j → 2 ≤ nsq (Q k - Q (i + 1))) :
    row Q i j + ang (Q j - Q i) (Q j - Q (i + 1)) =
      ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) + row Q (i + 1) j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [row_succ (by omega), row_self, row_self, zero_add, add_zero]
    refine ang_add (dot_pos (h₀ _ (by omega) (by omega)) (h₀ _ (by omega) (by omega)) ?_)
      (dot_pos (h₀ _ (by omega) (by omega)) (h₁ _ (by omega) (by omega)) ?_)
    · exact (nsq_step (hs (i + 1) (by omega))).1
    · exact (nsq_step (hs i (by omega))).2
  | succ j hj ih =>
    have ih := ih (fun k hk ↦ hs k (by omega)) (fun k h h' ↦ h₀ k h (by omega))
      fun k h h' ↦ h₁ k h (by omega)
    have d₀ := h₀ j (by omega) (by omega)
    have d₀' := h₀ (j + 1) (by omega) le_rfl
    have d₁ := h₁ j (by omega) (by omega)
    have d₁' := h₁ (j + 1) (by omega) le_rfl
    have sj := hs j (by omega)
    have si := hs i (by omega)
    have c₁ := ang_add (dot_pos d₀ d₀' (nsq_step sj).1) (dot_pos d₀' d₁' (nsq_step si).2)
    have c₂ := ang_add (dot_pos d₀ d₁ (nsq_step si).2) (dot_pos d₁ d₁' (nsq_step sj).1)
    rw [row_succ (by omega), row_succ (by omega)]
    linarith

/-- The angles between the steps of a simple path, seen from both ends. -/
theorem sum_ang_open {m : ℕ} (hs : ∀ k < m + 1, nsq (Q (k + 1) - Q k) = 2)
    (h : ∀ i j, i < j → j ≤ m + 1 → 2 ≤ nsq (Q j - Q i)) :
    ∑ i ∈ range m, ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) = row Q 0 (m + 1) +
      ∑ i ∈ range m, ang (Q i - Q (m + 1)) (Q (i + 1) - Q (m + 1)) := by
  have key : ∀ i ∈ range m, ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) =
      (row Q i (m + 1) - row Q (i + 1) (m + 1)) +
        ang (Q i - Q (m + 1)) (Q (i + 1) - Q (m + 1)) := by
    intro i hi
    rw [mem_range] at hi
    have := row_add (Q := Q) (i := i) (j := m + 1) (by omega) hs (fun k h₁ h₂ ↦ h i k h₁ h₂)
      fun k h₁ h₂ ↦ h (i + 1) k h₁ h₂
    rw [← ang_neg (Q i - _), neg_sub, neg_sub]
    linarith
  rw [sum_congr rfl key, sum_add_distrib, sum_range_sub', row_self, sub_zero]

/-- The angles between the steps of a simple closed path, seen from its first point. -/
theorem sum_ang_closed {m : ℕ} (hm : 1 ≤ m) (hs : ∀ k < m + 2, nsq (Q (k + 1) - Q k) = 2)
    (hc : Q (m + 2) = Q 0)
    (h : ∀ i j, i < j → j ≤ m + 2 → (i ≠ 0 ∨ j ≠ m + 2) → 2 ≤ nsq (Q j - Q i)) :
    ∑ i ∈ range (m + 1), ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) =
      2 * row Q 0 (m + 1) + ang (Q (m + 2) - Q (m + 1)) (Q 1 - Q 0) := by
  have r₀ := row_add (Q := Q) (i := 0) (j := m + 1) (by omega) (fun k hk ↦ hs k (by omega))
    (fun k h₁ h₂ ↦ h 0 k h₁ (by omega) (.inr (by omega)))
    fun k h₁ h₂ ↦ h 1 k h₁ (by omega) (.inl one_ne_zero)
  have key : ∀ i ∈ range m, ang (Q (i + 1 + 1) - Q (i + 1)) (Q (i + 1 + 2) - Q (i + 1 + 1)) =
      (row Q (i + 1) (m + 2) - row Q (i + 1 + 1) (m + 2)) +
        ang (Q (i + 1) - Q 0) (Q (i + 2) - Q 0) := by
    intro i hi
    rw [mem_range] at hi
    have := row_add (Q := Q) (i := i + 1) (j := m + 2) (by omega) hs
      (fun k h₁ h₂ ↦ h (i + 1) k h₁ h₂ (.inl (by omega)))
      fun k h₁ h₂ ↦ h (i + 1 + 1) k h₁ h₂ (.inl (by omega))
    rw [← ang_neg (Q (i + 1) - Q 0), neg_sub, neg_sub, ← hc]
    linarith
  have r₁ : row Q 0 (m + 1) = ∑ i ∈ range m, ang (Q (i + 1) - Q 0) (Q (i + 2) - Q 0) := by
    rw [row, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ ↦ ?_
    rw [show 0 + 1 + i = i + 1 by omega]
  have r₂ : row Q 1 (m + 2) = row Q 1 (m + 1) + ang (Q (m + 1) - Q 1) (Q (m + 2) - Q 1) :=
    row_succ (by omega)
  have r₃ : ang (Q (m + 1) - Q 0) (Q (m + 1) - Q 1) + ang (Q (m + 1) - Q 1) (Q (m + 2) - Q 1) =
      ang (Q (m + 2) - Q (m + 1)) (Q 1 - Q 0) := by
    rw [ang_add, ← ang_neg, neg_sub, neg_sub, hc]
    · exact dot_pos (h 0 (m + 1) (by omega) (by omega) (.inr (by omega)))
        (h 1 (m + 1) (by omega) (by omega) (.inl one_ne_zero)) (nsq_step (hs 0 (by omega))).2
    · exact dot_pos (h 1 (m + 1) (by omega) (by omega) (.inl one_ne_zero))
        (h 1 (m + 2) (by omega) le_rfl (.inl one_ne_zero)) (nsq_step (hs (m + 1) (by omega))).1
  rw [sum_range_succ', sum_congr rfl key, sum_add_distrib,
    sum_range_sub' (fun i ↦ row Q (i + 1) (m + 2)), row_self, sub_zero, ← r₁]
  simp only [zero_add] at r₀ ⊢
  linarith

end Secants

end StatMech.Tiles
