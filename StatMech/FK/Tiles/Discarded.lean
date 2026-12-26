module

public import StatMech.FK.Tiles.PlacedSchedule

/-!
# Discarding a sibling with an actual leaf estimate

A sibling produced by an axis cut contributes its full half-weight. If the
leaf test holds, it needs no further extraction and no diagonal coordinates.
The extra witnesses below have no selected copies and cannot initiate a
median step. They leave the angular graph unchanged.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.Inventory.Projected

/-- Admit a checked product as a terminal state only at the entrance depth. -/
def withStops {M : ℕ} (R : ℕ → Comb M → Projected → Prop) (d : ℕ)
    (L : Comb M → Prop) (e : ℕ) (N : Comb M) (U : Projected) : Prop :=
  R e N U ∨ (e = d ∧ U.copies = [] ∧ L N)

variable {M r d : ℕ} {R : ℕ → Comb M → Projected → Prop} {L : Comb M → Prop}
  {B : BoxFrame M} {cs : List (BoxFrame.Seam M × Bool)} {gap width : ℝ}

/-- Each actual sibling on the chosen path is tested before giving it an empty list. -/
theorem free_withStops (pos : 0 < gap) (free : B.Free r L cs) :
    B.Free r (fun N ↦ live (withStops R d L) gap d N []) cs := by
  induction cs generalizing B with
  | nil => trivial
  | cons a cs ih =>
    obtain ⟨clear, paid, next⟩ := free
    exact ⟨clear, ⟨⟨[], ∅⟩, .inr ⟨rfl, rfl, paid⟩, ⟨pos, .nil, by simp⟩, rfl⟩, ih next⟩

/-- Every median still uses the original norm inequality and both actual children. -/
theorem Rule.withStops {op : Bool → Comb M → ℝ → Comb M → Comb M → Prop}
    (h : Rule R gap width op) (d : ℕ) (L : Comb M → Prop) :
    Rule (Projected.withStops R d L) gap width op := by
  intro e N U xs c ys real safe eq mid
  rcases real with real | ⟨_, none, _⟩
  · obtain ⟨a, X, Y, step, left, right⟩ := h real safe eq mid
    exact ⟨a, X, Y, step, .inl left, .inl right⟩
  simp [none] at eq

end StatMech.Tiles.Diagram.Inventory.Projected
