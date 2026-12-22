module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The double sum behind inverse-square site-bond percolation

`doubleSum n` is the sum of `(b + c + 3)⁻²` over `b, c < n`. It is at least `log ((n + 3) / 3) - 1`,
so `exp (-α * doubleSum n)` is summable for `α > 1`.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.SiteBond

/-- The sum of `(b + c + 3)⁻²` over `b, c < n`. -/
def doubleSum (n : ℕ) : ℝ := ∑ b ∈ range n, ∑ c ∈ range n, 1 / ((b : ℝ) + c + 3) ^ 2

private theorem telescope (n : ℕ) {u : ℝ} (hu : 0 < u) :
    1 / u - 1 / (u + n) ≤ ∑ c ∈ range n, 1 / (u + c) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : 0 < u + n := by positivity
    have h1 : 1 / (u + n) - 1 / (u + n + 1) ≤ 1 / (u + n) ^ 2 := by
      rw [div_sub_div _ _ h.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    rw [← add_assoc]
    linarith

private theorem log_le_harmonic (n : ℕ) :
    Real.log ((n + 3) / 3) ≤ ∑ b ∈ range n, 1 / ((b : ℝ) + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : (0 : ℝ) < n + 3 := by positivity
    have h1 : Real.log (((n + 1 : ℕ) + 3) / 3) =
        Real.log ((n + 3) / 3) + Real.log ((n + 4) / (n + 3)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 4) / (n + 3) by positivity)
    have h3 : ((n : ℝ) + 4) / (n + 3) - 1 = 1 / (n + 3) := by field_simp; ring
    linarith

/-- The double sum grows at least logarithmically. -/
theorem le_doubleSum (n : ℕ) : Real.log ((n + 3) / 3) - 1 ≤ doubleSum n := by
  have h1 (b : ℕ) : 1 / ((b : ℝ) + 3) - 1 / (b + 3 + n) ≤
      ∑ c ∈ range n, 1 / ((b : ℝ) + c + 3) ^ 2 := by
    refine (telescope n (show (0 : ℝ) < b + 3 by positivity)).trans_eq ?_
    exact sum_congr rfl fun c _ ↦ by ring_nf
  have h2 : ∑ b ∈ range n, 1 / ((b : ℝ) + 3 + n) ≤ 1 := by
    calc ∑ b ∈ range n, 1 / ((b : ℝ) + 3 + n) ≤ ∑ _b ∈ range n, 1 / ((n : ℝ) + 3) :=
          sum_le_sum fun b _ ↦ one_div_le_one_div_of_le (by positivity)
            (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
      _ = n / (n + 3) := by simp [div_eq_mul_inv]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h3 := sum_le_sum fun b (_ : b ∈ range n) ↦ h1 b
  rw [sum_sub_distrib] at h3
  have h4 := log_le_harmonic n
  unfold doubleSum
  linarith

/-- The weight that bounds the failure probability at distance `k` from an end of the block. -/
def endWeight (α : ℝ) (k : ℕ) : ℝ := (6 * Real.exp 1 / (k + 1)) ^ α

theorem endWeight_nonneg (α : ℝ) (k : ℕ) : 0 ≤ endWeight α k := by
  unfold endWeight; positivity

theorem exp_doubleSum_le {α : ℝ} (hα : 0 < α) {n k : ℕ} (h : k + 1 ≤ 2 * (n + 3)) :
    Real.exp (-(α * doubleSum n)) ≤ endWeight α k := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h' : ((k : ℝ) + 1) ≤ 2 * (n + 3) := by exact_mod_cast h
  have h1 : Real.log ((k + 1) / 6) ≤ Real.log ((n + 3) / 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (6 * Real.exp 1 / (k + 1)) = 1 - Real.log ((k + 1) / 6) := by
    rw [show 6 * Real.exp 1 / ((k : ℝ) + 1) = Real.exp 1 / ((k + 1) / 6) by field_simp,
      Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [endWeight, Real.rpow_def_of_pos (by positivity), h2]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [le_doubleSum n]

theorem summable_endWeight {α : ℝ} (hα : 1 < α) : Summable (endWeight α) := by
  have h := (Real.summable_one_div_nat_rpow.mpr hα).comp_injective (add_left_injective 1)
  refine (h.mul_left ((6 * Real.exp 1) ^ α)).congr fun k ↦ ?_
  simp only [Function.comp_apply, endWeight]
  rw [Real.div_rpow (by positivity) (by positivity)]
  push_cast
  ring

/-- The weights far from the end have small total. -/
theorem exists_endWeight_tail {α : ℝ} (hα : 1 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : Finset ℕ, (∀ k ∈ s, m ≤ k) → ∑ k ∈ s, endWeight α k ≤ δ := by
  obtain ⟨s₀, h₀⟩ := summable_iff_vanishing_norm.mp (summable_endWeight hα) δ hδ
  refine ⟨s₀.sup id + 1, fun s hs ↦ ?_⟩
  have hd : Disjoint s s₀ := disjoint_left.mpr fun k hk hk' ↦ by
    have := hs k hk
    have := le_sup (f := id) hk'
    simp only [id_eq] at this
    omega
  exact (le_abs_self _).trans (h₀ s hd).le

end StatMech.SiteBond
