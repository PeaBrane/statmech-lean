module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# A double sum of inverse squares

The sum of `1 / (p + p' + 2)²` over `g ≤ p, p' < A` is at least `log (A / (2 (g + 1))) - 1`, and
leaving out `M` rows and `M` columns costs at most `2 M / g`.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Excess.InterfaceSum

/-- The summand. -/
def term (p r : ℕ) : ℝ := (((p + r + 2 : ℕ) : ℝ) ^ 2)⁻¹

theorem term_nonneg (p r : ℕ) : 0 ≤ term p r := by unfold term; positivity

theorem term_comm (p r : ℕ) : term p r = term r p := by unfold term; rw [add_comm p r]

theorem sum_row_le {g A : ℕ} (hg : 1 ≤ g) (h : g ≤ A) (p : ℕ) :
    ∑ r ∈ Ico g A, term p r ≤ (g : ℝ)⁻¹ := by
  have key : ∑ r ∈ Ico g A, term p r ≤ ((p + g + 1 : ℕ) : ℝ)⁻¹ - ((p + A + 1 : ℕ) : ℝ)⁻¹ := by
    induction A, h using Nat.le_induction with
    | base => simp
    | succ A hA ih =>
      rw [sum_Ico_succ_top hA]
      have : term p A ≤ ((p + A + 1 : ℕ) : ℝ)⁻¹ - ((p + (A + 1) + 1 : ℕ) : ℝ)⁻¹ := by
        have h₁ : ((p + (A + 1) + 1 : ℕ) : ℝ) = ((p + A + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have h₂ : ((p + A + 2 : ℕ) : ℝ) = ((p + A + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hy : (0 : ℝ) < ((p + A + 1 : ℕ) : ℝ) := by positivity
        rw [term, h₁, h₂]
        set y := ((p + A + 1 : ℕ) : ℝ)
        rw [inv_sub_inv hy.ne' (by positivity), add_sub_cancel_left, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  have h₁ : (0 : ℝ) ≤ ((p + A + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have h₂ : ((p + g + 1 : ℕ) : ℝ)⁻¹ ≤ (g : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (Nat.cast_le.mpr (by omega))
  linarith

theorem le_sum_row {g A : ℕ} (h : g ≤ A) (p : ℕ) :
    ((p + g + 2 : ℕ) : ℝ)⁻¹ - ((p + A + 2 : ℕ) : ℝ)⁻¹ ≤ ∑ r ∈ Ico g A, term p r := by
  induction A, h using Nat.le_induction with
  | base => simp
  | succ A hA ih =>
    rw [sum_Ico_succ_top hA]
    have : ((p + A + 2 : ℕ) : ℝ)⁻¹ - ((p + (A + 1) + 2 : ℕ) : ℝ)⁻¹ ≤ term p A := by
      have h₁ : ((p + (A + 1) + 2 : ℕ) : ℝ) = ((p + A + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hy : (0 : ℝ) < ((p + A + 2 : ℕ) : ℝ) := by positivity
      rw [term, h₁]
      set y := ((p + A + 2 : ℕ) : ℝ)
      rw [inv_sub_inv hy.ne' (by positivity), add_sub_cancel_left, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith

theorem log_le_sum_inv {g A : ℕ} (h : g ≤ A) :
    Real.log ((A + g + 2 : ℕ) : ℝ) - Real.log ((g + g + 2 : ℕ) : ℝ) ≤
      ∑ p ∈ Ico g A, ((p + g + 2 : ℕ) : ℝ)⁻¹ := by
  induction A, h using Nat.le_induction with
  | base => simp
  | succ A hA ih =>
    rw [sum_Ico_succ_top hA]
    have : Real.log ((A + 1 + g + 2 : ℕ) : ℝ) - Real.log ((A + g + 2 : ℕ) : ℝ) ≤
        ((A + g + 2 : ℕ) : ℝ)⁻¹ := by
      have h₁ : ((A + 1 + g + 2 : ℕ) : ℝ) = ((A + g + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hy : (0 : ℝ) < ((A + g + 2 : ℕ) : ℝ) := by positivity
      rw [h₁]
      set y := ((A + g + 2 : ℕ) : ℝ)
      rw [← Real.log_div (by positivity) hy.ne', add_div, div_self hy.ne', one_div]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + y⁻¹)
      linarith
    linarith

theorem le_sum_square {g A : ℕ} (hA : 1 ≤ A) (h : g ≤ A) :
    Real.log (A / (2 * (g + 1))) - 1 ≤ ∑ p ∈ Ico g A, ∑ r ∈ Ico g A, term p r := by
  have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have h₁ : ∑ p ∈ Ico g A, (((p + g + 2 : ℕ) : ℝ)⁻¹ - (A : ℝ)⁻¹) ≤
      ∑ p ∈ Ico g A, ∑ r ∈ Ico g A, term p r := by
    refine sum_le_sum fun p _ ↦ le_trans (sub_le_sub_left ?_ _) (le_sum_row h p)
    exact inv_anti₀ hA' (Nat.cast_le.mpr (by omega))
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at h₁
  have h₂ : ((A - g : ℕ) : ℝ) * (A : ℝ)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hA', one_mul]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h₃ := log_le_sum_inv h
  have h₄ : Real.log (A / (2 * (g + 1))) ≤
      Real.log ((A + g + 2 : ℕ) : ℝ) - Real.log ((g + g + 2 : ℕ) : ℝ) := by
    rw [Real.log_div hA'.ne' (by positivity)]
    refine sub_le_sub (Real.log_le_log hA' (Nat.cast_le.mpr (by omega))) (le_of_eq ?_)
    congr 1
    push_cast
    ring
  linarith

/-- The double sum with few rows and columns left out. -/
theorem le_sum_filled {g A M : ℕ} (hg : 1 ≤ g) (h : g ≤ A) {P P' : Finset ℕ} (hP : P ⊆ Ico g A)
    (hP' : P' ⊆ Ico g A) (hM : (Ico g A \ P).card ≤ M) (hM' : (Ico g A \ P').card ≤ M) :
    Real.log (A / (2 * (g + 1))) - 1 - 2 * M / g ≤ ∑ p ∈ P, ∑ r ∈ P', term p r := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have h₀ := le_sum_square (hg.trans h) h
  have hinv : (0 : ℝ) ≤ (g : ℝ)⁻¹ := by positivity
  have h₁ : ∑ p ∈ Ico g A \ P, ∑ r ∈ Ico g A, term p r ≤ M * (g : ℝ)⁻¹ := by
    refine (sum_le_card_nsmul _ _ _ fun p _ ↦ sum_row_le hg h p).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) hinv
  have h₂ : ∑ p ∈ P, ∑ r ∈ Ico g A \ P', term p r ≤ M * (g : ℝ)⁻¹ := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (g : ℝ)⁻¹ fun r _ ↦ ?_).trans ?_
    · refine le_trans (sum_le_sum_of_subset_of_nonneg hP fun p _ _ ↦ term_nonneg p r) ?_
      simp only [term_comm _ r]
      exact sum_row_le hg h r
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM') hinv
  have h₃ := sum_sdiff (f := fun p ↦ ∑ r ∈ Ico g A, term p r) hP
  have h₄ : ∑ p ∈ P, ∑ r ∈ Ico g A, term p r =
      ∑ p ∈ P, ∑ r ∈ Ico g A \ P', term p r + ∑ p ∈ P, ∑ r ∈ P', term p r := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ (sum_sdiff hP').symm
  have h₅ : 2 * (M : ℝ) / g = M * (g : ℝ)⁻¹ + M * (g : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
  linarith

end StatMech.Excess.InterfaceSum
