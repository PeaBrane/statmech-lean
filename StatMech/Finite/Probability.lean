module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import StatMech.Finite.Weight

/-! Normalized point masses for finite expectations. -/
@[expose] public section
noncomputable section

open Finset
namespace StatMech.Weight

variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

def prob (x : Ω) : ℝ := μ.total⁻¹ * μ.mass x

theorem prob_nonneg : 0 ≤ μ.prob :=
  fun x ↦ mul_nonneg (inv_nonneg.mpr μ.total_pos.le) (μ.nonneg x)

theorem sum_prob : ∑ x, μ.prob x = 1 := by
  unfold prob
  rw [← mul_sum]
  exact inv_mul_cancel₀ μ.total_pos.ne'

theorem prob_le_one (x : Ω) : μ.prob x ≤ 1 :=
  (single_le_sum (fun y _ ↦ μ.prob_nonneg y) (mem_univ x)).trans_eq μ.sum_prob

theorem expect_prob (f : Ω → ℝ) :
    μ.expect f = ∑ x, μ.prob x * f x := by
  simp only [expect, smul_eq_mul, prob, mul_sum, mul_assoc]

/-- Finite expectations preserve pointwise bounds. -/
theorem expect_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g := by
  rw [expect_prob, expect_prob]
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (μ.prob_nonneg x)

end StatMech.Weight
