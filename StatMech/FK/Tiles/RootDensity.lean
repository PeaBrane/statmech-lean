module

public import StatMech.FK.Tiles.CutoffBaseline
public import StatMech.FK.Tiles.LeafEvents

/-!
# Lower density for the original tilt

Compare a local event and an exterior event by testing their two
trace patterns. All means here are normalized. The cost of switching
between loop and bond means must be paid on each of three events.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M]

/-- Event inequality with a normalization-independent payment C.
The two trace equalities can be empty events. -/
def TraceLower (E : ((Tile M → Bool) → ℝ) → ℝ) (I R : Finset (Tile M)) (C : ℝ) : Prop :=
  ∀ η ξ, E (fun τ ↦ if switchTrace I τ = ξ then 1 else 0) *
    E (fun τ ↦ if switchTrace Rᶜ τ = η then 1 else 0) ≤
      C * E (fun τ ↦ if switchTrace Rᶜ τ = η ∧ switchTrace I τ = ξ then 1 else 0)

/-- A field of the root test, in a form insensitive to empty exterior patterns. -/
theorem lowerDensity_iff {w : (Tile M → Bool) → ℝ} {I R : Finset (Tile M)} {c : ℝ} :
    LowerDensity w I R c ↔ TraceLower (fun X ↦ ∑ τ, w τ * X τ) I R (exp c) := by
  simp only [LowerDensity, TraceLower, exp_neg, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_filter, mul_assoc, inv_mul_le_iff₀ (exp_pos _)]

end StatMech.Tiles.Diagram
