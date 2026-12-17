module

public import StatMech.CMR.Cut

/-! Finite expansions for an exterior system with boundary marks indexed by cut edges.
Summing the interior sign selects even subsets for the total and odd ones for the overlap. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.CMR

variable {E Ω : Type*} [Fintype E] [Fintype Ω]

private theorem cut_fixed (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ)
    (b : Bool) (s : ℝ) :
    (∑ σ, ∑ τ, cutWeight t w X b σ τ * (s * Y σ * Y τ)) =
      ∑ F : Finset E, s * (-spin b) ^ F.card * (coeff t F * (moment w X Y F) ^ 2) := by
  simp only [cutWeight, sub_eq_add_neg, ← neg_mul, prod_one_add, powerset_univ,
    prod_mul_distrib, prod_const, coeff, moment, sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl

/-- Total weight of the two exterior replicas and the interior overlap sign. -/
theorem cut_total (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) :
    (∑ b : Bool, ∑ σ, ∑ τ, cutWeight t w X b σ τ) = 2 * evenSum t w X := by
  have h (b : Bool) := cut_fixed t w X (fun _ ↦ 1) b 1
  simp only [mul_one, one_mul] at h
  simp only [h, evenSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ ↦ ?_
  by_cases hp : Even F.card <;> simp [spin, Tilt.sign, neg_one_pow_eq_ite, hp]

/-- Inserting the overlap leaves only odd subsets, with the negative sign from the cut. -/
theorem cut_overlap (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) :
    (∑ b : Bool, ∑ σ, ∑ τ, cutWeight t w X b σ τ * (spin b * Y σ * Y τ)) =
      -(2 * oddSum t w X Y) := by
  simp only [cut_fixed, oddSum, mul_sum, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun F _ ↦ ?_
  by_cases hp : Even F.card <;> simp [spin, Tilt.sign, ← Nat.not_even_iff_odd, hp]
  ring

private theorem signed_fixed (t ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ)
    (b : Bool) :
    (∑ σ, w σ * (spin b * Y σ) * ∏ e, (1 + ε e * t e * spin b * X e σ)) =
      ∑ F : Finset E, spin b * (spin b) ^ F.card * (coeff ε F * coeff t F * moment w X Y F) := by
  simp only [prod_one_add, powerset_univ, prod_mul_distrib, prod_const, coeff, moment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl

/-- The ordinary signed star expansion has one exterior moment per odd subset. -/
theorem signed_sum (t ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) :
    (∑ b : Bool, ∑ σ, w σ * (spin b * Y σ) * ∏ e, (1 + ε e * t e * spin b * X e σ)) =
      2 * oddLinear t ε w X Y := by
  simp only [signed_fixed, oddLinear, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ ↦ ?_
  by_cases hp : Even F.card <;> simp [spin, Tilt.sign, ← Nat.not_even_iff_odd, hp]
  ring

end StatMech.CMR
