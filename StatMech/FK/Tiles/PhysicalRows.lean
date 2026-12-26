module

public import StatMech.FK.Tiles.ProjectedBand
public import StatMech.FK.Tiles.BranchPlacement

/-!
# Physical indices at a selected median

Every entry of the sorted grid comes from a unique box of the final frame.
All other boxes are protected. The row of a reflected child is then determined
by its integer diagonal seam, with the same original type.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame.Readout
open Inventory Classical

variable {M n d : ℕ} {frame q : BoxFrame M} {ds : List (Seam M × Bool)}
  {tag : frame.ι → Bool} {gap : ℝ} {realizes : ℕ → Comb M → Projected → Prop}
  {α : Type} {grid : Finset (α × Bool)}
  {e : ↥grid ↪ frame.Copies ds} {L : frame.Copies ds → ℤ × ℤ} {guards : Set ℝ}

/-- Use the actual integer lifts and the actual ordering, before testing the
exterior insertions against the angular estimate. -/
def centerRows (b : q.ι ≃ frame.Copies ds)
    (center : ∀ i, q.boxes.center i = Diagram.Seam.lift M (L (b i)))
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|)
    (hg : 0 < gap) (order : List (frame.Copies ds))
    (perm : List.Perm order (grid.attach.map e).toList) :
    let A := markers tag e L n guards
    q.CenterRows (A.readout order A.time A.protectedLevels) n := by
  let row (i : q.ι) := (L (b i)).2 - (L (b i)).1
  let label (i : q.ι) := tag (b i).val.1
  let val (i : frame.Copies ds) := (intercept n (L i), tag i.val.1)
  have eq (i : q.ι) : ((row i : ℝ) / n, label i) = val (b i) := by
    simp only [val, label, row, intercept, Int.cast_sub]
  refine ⟨row, label, ?_, ?_⟩
  · intro i
    rw [center]
    simp only [row, Int.cast_sub, Diagram.Seam.lift]
  constructor
  · intro i
    rw [eq]
    by_cases h : b i ∈ grid.attach.map e
    · exact Or.inr (List.mem_map.mpr ⟨b i, perm.mem_iff.mpr (Finset.mem_toList.mpr h), rfl⟩)
    exact Or.inl (Or.inr (Finset.mem_image.mpr
      ⟨b i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
  · intro z hz
    change z ∈ order.map val at hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    refine ⟨b.symm j, ?_, ?_⟩
    · exact (eq _).trans (congrArg val (b.apply_symm_apply _))
    intro i hi
    rw [eq] at hi
    apply b.injective
    rw [b.apply_symm_apply]
    by_contra h
    have t := apart (b i) j h
    have et : intercept n (L (b i)) = intercept n (L j) := congrArg Prod.fst hi
    rw [et, sub_self, abs_zero] at t
    linarith

/-- It suffices to realize the ordered states carrying their physical signed
rows. Each selected position then has a unique box index. -/
theorem physical_of_rows (apart : ∀ i j, i ≠ j →
      2 * gap < |intercept n (L i) - intercept n (L j)|) (hg : 0 < gap)
    (physical : ∀ order, List.Perm order (grid.attach.map e).toList →
      let A := markers tag e L n guards
      let U := A.readout order A.time A.protectedLevels
      U.Safe gap → q.CenterRows U n → realizes d q.terms U) :
    Physical tag e L guards q n d gap realizes := by
  intro b center order perm safe
  exact physical order perm safe (centerRows b center apart hg order perm)

end StatMech.Tiles.Diagram.BoxFrame.Readout
