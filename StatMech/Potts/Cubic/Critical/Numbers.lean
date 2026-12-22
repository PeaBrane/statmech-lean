module

public import StatMech.Finite.Probability
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Fin

/-! Trial laws for three and four colors, and the resulting bounds on the coupling. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Cubic.Critical

/-- One color has weight `a` and the others have weight one. -/
def trial (q : ℕ) [NeZero q] (a : ℝ) (ha : 0 < a) : Weight (Fin q) where
  mass c := if c = 0 then a else 1
  nonneg c := by split <;> linarith
  pos := sum_pos (fun c _ ↦ by split <;> linarith) ⟨0, mem_univ _⟩

theorem trial_pos (q : ℕ) [NeZero q] {a : ℝ} (ha : 0 < a) (c : Fin q) :
    0 < (trial q a ha).prob c := by
  refine mul_pos (inv_pos.mpr (Weight.total_pos _)) ?_
  change 0 < if c = 0 then a else 1
  split <;> linarith

theorem trial_three : ∑ c, (trial 3 4 four_pos).prob c ^ 2 = 1 / 2 ∧
    Real.log 3 + ∑ c, (trial 3 4 four_pos).prob c * Real.log ((trial 3 4 four_pos).prob c) =
      Real.log 2 / 3 := by
  have ht : (trial 3 4 four_pos).total = 6 := by
    simp [Weight.total, trial, Fin.sum_univ_succ]
    norm_num
  have h0 : (trial 3 4 four_pos).prob 0 = 2 / 3 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have h1 : (trial 3 4 four_pos).prob 1 = 1 / 6 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have h2 : (trial 3 4 four_pos).prob 2 = 1 / 6 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one, l6]
  constructor <;> ring

theorem trial_four : ∑ c, (trial 4 9 (by norm_num)).prob c ^ 2 = 7 / 12 ∧
    Real.log 4 + ∑ c, (trial 4 9 (by norm_num)).prob c *
      Real.log ((trial 4 9 (by norm_num)).prob c) = Real.log 3 / 2 := by
  have h9 : (0 : ℝ) < 9 := by norm_num
  have ht : (trial 4 9 h9).total = 12 := by
    simp [Weight.total, trial, Fin.sum_univ_succ]
    norm_num
  have h0 : (trial 4 9 h9).prob 0 = 3 / 4 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have h1 : (trial 4 9 h9).prob 1 = 1 / 12 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have h2 : (trial 4 9 h9).prob 2 = 1 / 12 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have h3 : (trial 4 9 h9).prob 3 = 1 / 12 := by
    rw [Weight.prob, ht]; norm_num [trial]
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [← l4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, l12, l4]
  constructor <;> ring

end StatMech.Cubic.Critical
