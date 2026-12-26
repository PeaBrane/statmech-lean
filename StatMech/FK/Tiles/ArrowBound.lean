module

public import StatMech.FK.Tiles.PatchBound
public import StatMech.FK.Tiles.PatchCancellation
public import StatMech.FK.Tiles.PatchVacuum

/-!
# Uniform bound on relative arrow insertions

Only empty loops meeting the support survive cancellation. Their vacuum sum has norm
at least one, so the support size controls the ratio independently of the loop lengths.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {F : Finset (Flag M)} {lam : ℝ}

/-- At fixed switches the norm of an insertion relative to the empty arrow sum is bounded
in terms of the angle and the number of flags supporting the diagram. -/
theorem norm_arrowInsertion_le (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hs : D.SupportedOn F) (σ : Tile M → Bool) :
    ‖D.arrowInsertion lam σ‖ ≤ (2 * max 1 ((2 * sin lam) ^ (-(1 / 2) : ℝ))) ^ #F := by
  let A := F.biUnion ((empty M).strand σ)
  have hFA : F ⊆ A := fun f hf ↦ mem_biUnion.mpr ⟨f, hf, mem_strand_self⟩
  have hA : LoopClosed σ A := by
    intro f hf
    obtain ⟨g, hg, hgf⟩ := mem_biUnion.mp hf
    have hS := strand_mem (empty M) σ g
    exact ⟨mem_biUnion.mpr ⟨g, hg, pass_mem hS hgf⟩, mem_biUnion.mpr ⟨g, hg, opp_mem hS hgf rfl⟩⟩
  have hit : ∀ f ∈ A, ∃ g ∈ F, g ∈ (empty M).strand σ f := by
    intro f hf
    obtain ⟨g, hg, hgf⟩ := mem_biUnion.mp hf
    refine ⟨g, hg, ?_⟩
    rw [strand_eq (fun _ ↦ rfl) hgf]
    exact mem_strand_self
  have hsin := sin_nonneg_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos])
  rw [arrowInsertion_eq_patch he h₀ h₁ hs hFA hA, norm_div]
  exact (div_le_self (norm_nonneg _) (one_le_norm_arrowPatch_empty hA he h₀ h₁)).trans
    (norm_arrowPatch_le hsin hs hA hFA hit)

/-- A common upper bound on the support size gives the same estimate on every even torus. -/
theorem norm_arrowInsertion_le_of_card_le {n : ℕ} (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hs : D.SupportedOn F) (hF : #F ≤ n) (σ : Tile M → Bool) :
    ‖D.arrowInsertion lam σ‖ ≤ (2 * max 1 ((2 * sin lam) ^ (-(1 / 2) : ℝ))) ^ n :=
  (norm_arrowInsertion_le he h₀ h₁ hs σ).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le one_le_two (le_max_left _ _)) hF)

end StatMech.Tiles.Diagram
