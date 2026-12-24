module

public import StatMech.FK.Tiles.Caps

/-!
# The bound for one leaf

* `Diagram.norm_value_le`: the value of a regular diagram is at most a sum over the switches. Each
  loop of the capped diagram has the factor `2 cos lam`. Each passage and each marked side costs
  `2 / sin lam`, and the marks, tips and distant points have their local factors.
* `Diagram.norm_value_le_passages`: the same bound without the cost of the marked sides.

This is the bound (5.1) of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534) for
one leaf of a reflection scheme. Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {D : Diagram M}

theorem strandFactor_nonneg (hsin : 0 < sin lam) (hcos : 0 < cos lam) (S : Finset (Flag M)) :
    0 ≤ D.strandFactor lam r S := by
  unfold strandFactor arcWeight
  refine mul_nonneg (mul_nonneg (prod_nonneg fun f _ ↦ ?_) ?_) (prod_nonneg fun v _ ↦ ?_) <;>
    split_ifs <;> positivity

/-- **The bound for one leaf**, without a factor for the marked steps. -/
theorem norm_value_le_passages (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hD : D.Regular r)
    {cap : Flag M → Flag M} (hcap : D.Caps cap) :
    ‖D.value lam‖ ≤ ∑ σ : Tile M → Bool, switchWeight lam ^ (M ^ 2) *
      (2 * cos lam) ^ D.loops cap σ *
      (2 / sin lam) ^ D.passages r σ * D.localFactor lam r σ := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 1 ≤ 2 * cos lam := by
    have := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at this
    linarith
  have hsw : 0 ≤ switchWeight lam :=
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])) hsin.le
  have hfac := strandFactor_nonneg (D := D) (r := r) hsin (by linarith)
  rw [value_eq]
  refine (_root_.norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsw, mul_assoc,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hS := Diagram.norm_sum_le (lam := lam) (σ := σ) hD.wall_opp hD.source_opp
    (fun f hf ↦ (hD.string_source f hf).2)
    (B := fun S ↦ (if D.Counted r σ S then 2 * cos lam else 1) *
      (2 / sin lam) ^ (if D.Passes r σ S then 1 else 0) * D.strandFactor lam r S)
    (fun S _ ↦ mul_nonneg (mul_nonneg (by split_ifs <;> linarith) (by positivity)) (hfac S))
    fun c hc S hS ↦ norm_part_le hD h₀ h₁ hc hS
  refine hS.trans ?_
  have hpass : ∑ S ∈ D.strands σ, (if D.Passes r σ S then 1 else 0) = D.passages r σ := by
    rw [← card_filter]
    exact congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hpass, ← localFactor_eq, prod_ite,
    prod_const_one, mul_one, prod_const, mul_assoc]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hcos (card_counted_le hD hcap σ)) ?_
  rw [localFactor_eq]
  exact mul_nonneg (by positivity) (prod_nonneg fun S _ ↦ hfac S)

/-- **The bound for one leaf.** The sum on the right is over all switches. -/
theorem norm_value_le (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hD : D.Regular r)
    {cap : Flag M → Flag M} (hcap : D.Caps cap) :
    ‖D.value lam‖ ≤ ∑ σ : Tile M → Bool, switchWeight lam ^ (M ^ 2) *
      (2 * cos lam) ^ D.loops cap σ *
      (2 / sin lam) ^ (D.passages r σ + #{f | D.source f ≠ none}) * D.localFactor lam r σ := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hone : 1 ≤ 2 / sin lam := by rw [le_div_iff₀ hsin]; linarith [sin_le_one lam]
  have hsw : 0 ≤ switchWeight lam :=
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])) hsin.le
  refine (norm_value_le_passages h₀ h₁ hD hcap).trans (sum_le_sum fun σ _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hone (Nat.le_add_right _ _)) (by positivity)) ?_
  rw [localFactor_eq]
  exact prod_nonneg fun S _ ↦ strandFactor_nonneg hsin hcos S

end Diagram
end StatMech.Tiles
