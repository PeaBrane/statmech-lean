module

public import StatMech.Finite.Probability
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Single-coordinate resampling and comparison for independent finite variables. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech

variable {I : Type*} [DecidableEq I] (C : Type*)

/-- Exchange a spare value with one coordinate. -/
def spareSwap (b : I) : ((I → C) × C) ≃ ((I → C) × C) :=
  let f := fun x : (I → C) × C => (Function.update x.1 b x.2, x.1 b)
  have h : Function.Involutive f := by
    rintro ⟨σ, c⟩
    simp [f]
  ⟨f, f, h, h⟩

namespace Weight
variable {Ω : Type*} [Fintype Ω]

variable [Fintype I] (μ : I → Weight Ω)

theorem sum_product_prob : ∑ x : I → Ω, ∏ i, (μ i).prob (x i) = 1 := by
  rw [← Fintype.prod_sum (fun i y ↦ (μ i).prob y)]
  simp [sum_prob]

def product : Weight (I → Ω) where
  mass x := ∏ i, (μ i).prob (x i)
  nonneg x := prod_nonneg (fun i _ ↦ (μ i).prob_nonneg _)
  pos := by rw [sum_product_prob]; exact zero_lt_one

theorem product_prob (x : I → Ω) : (product μ).prob x = ∏ i, (μ i).prob (x i) := by
  change (∑ x : I → Ω, ∏ i, (μ i).prob (x i))⁻¹ * (∏ i, (μ i).prob (x i)) = _
  rw [sum_product_prob, inv_one, one_mul]

variable (ν : I → Weight Ω)

private theorem swap_mass (i : I) (h : ∀ j, j ≠ i → ν j = μ j)
    (x : I → Ω) (y : Ω) :
    (product ν).prob (Function.update x i y) * (μ i).prob (x i) =
    (product μ).prob x * (ν i).prob y := by
  rw [product_prob, product_prob,
    ← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul univ (fun j ↦ (μ j).prob (x j)) (mem_univ i),
    Function.update_self, mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (mem_erase.mp hj).1, h j (mem_erase.mp hj).1]

/-- Refreshing one coordinate changes only that marginal of a product law. -/
theorem resample (i : I) (h : ∀ j, j ≠ i → ν j = μ j) (f : (I → Ω) → ℝ) :
    (product μ).expect (fun x ↦ (ν i).expect (fun y ↦ f (Function.update x i y))) =
      (product ν).expect f := by
  have hs := (spareSwap Ω i).sum_comp
    (fun p : (I → Ω) × Ω ↦ (product ν).prob p.1 * (μ i).prob p.2 * f p.1)
  simp only [Fintype.sum_prod_type] at hs
  change (∑ x : I → Ω, ∑ y, (product ν).prob (Function.update x i y) *
    (μ i).prob (x i) * f (Function.update x i y)) = _ at hs
  simp only [swap_mass μ ν i h] at hs
  simp only [expect_prob, mul_sum, ← mul_assoc]
  rw [hs]
  simp only [← sum_mul, ← mul_sum, sum_prob, mul_one]

/-- Compare two independent families by replacing one marginal at a time.
The response outside the chosen coordinate may use either family's values. -/
theorem independent_comparison {S : Type*} (D : Set S) (X Y : I → Ω → S)
    (hX : ∀ i x, X i x ∈ D) (hY : ∀ i y, Y i y ∈ D) (f : (I → S) → ℝ)
    (step : ∀ i z, (∀ j, z j ∈ D) →
      (μ i).expect (fun x ↦ f (Function.update z i (X i x))) ≤
      (ν i).expect (fun y ↦ f (Function.update z i (Y i y)))) :
    (product μ).expect (fun x ↦ f (fun i ↦ X i (x i))) ≤
    (product ν).expect (fun y ↦ f (fun i ↦ Y i (y i))) := by
  let law (s : Finset I) := fun i ↦ if i ∈ s then ν i else μ i
  let mix (s : Finset I) (x : I → Ω) := fun i ↦ if i ∈ s then Y i (x i) else X i (x i)
  suffices h : ∀ s, (product μ).expect (fun x ↦ f (fun i ↦ X i (x i))) ≤
      (product (law s)).expect (fun x ↦ f (mix s x)) by
    simpa [law, mix] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mix, law]
  | @insert i s hi ih =>
    refine ih.trans ?_
    have outside (j : I) (hj : j ≠ i) : law (insert i s) j = law s j := by simp [law, hj]
    rw [← resample (law s) (law s) i (fun _ _ ↦ rfl),
      ← resample (law s) (law (insert i s)) i outside]
    apply expect_mono
    intro x
    have hD (j : I) : mix s x j ∈ D := by
      unfold mix
      split
      · exact hY _ _
      · exact hX _ _
    have left (y : Ω) : mix s (Function.update x i y) =
        Function.update (mix s x) i (X i y) := by
      funext j
      by_cases hj : j = i
      · simp [hj, mix, hi]
      · simp [mix, hj]
    have right (y : Ω) : mix (insert i s) (Function.update x i y) =
        Function.update (mix s x) i (Y i y) := by
      funext j
      by_cases hj : j = i
      · simp [hj, mix]
      · simp [mix, hj]
    simp only [left, right, show law s i = μ i by simp [law, hi],
      show law (insert i s) i = ν i by simp [law]]
    exact step i _ hD

end Weight
end StatMech
