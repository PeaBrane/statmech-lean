module

public import StatMech.FK.Tiles.GridReadout

/-!
# Diagonal readout from a grid of surviving boxes

Select the image of the grid embedding and protect every other surviving stencil.
The same integer lifts determine the projection order, the excluded levels and
the correspondence with the centers in the final frame.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.Diagram.BoxFrame.Readout
open Fold Inventory

variable {M n d : ℕ} {p q : BoxFrame M} {cs : List (Seam M × Bool)} {gap : ℝ}
  {tag : p.ι → Bool} {realizes : ℕ → Comb M → Projected → Prop}
  {α : Type} {grid : Finset (α × Bool)}

/-- Protect the prescribed levels together with every unselected copy's intercept. -/
def markers (tag : p.ι → Bool) (e : ↥grid ↪ p.Copies cs) (x : p.Copies cs → ℤ × ℤ)
    (n : ℕ) (guards : Set ℝ) : Projected.Markers (p.Copies cs) where
  selected := grid.attach.map e
  time i := intercept n (x i)
  tag i := tag i.val.1
  walls := guards
  points := (Finset.univ \ grid.attach.map e).image (intercept n ∘ x)

/-- A physical interpretation only for safe orders of this embedding's image,
with all centers in the final frame accounted for by the same lift. -/
def Physical (tag : p.ι → Bool) (e : ↥grid ↪ p.Copies cs) (x : p.Copies cs → ℤ × ℤ)
    (guards : Set ℝ) (q : BoxFrame M) (n d : ℕ) (gap : ℝ)
    (realizes : ℕ → Comb M → Projected → Prop) : Prop :=
  let A := markers tag e x n guards
  ∀ (b : q.ι ≃ p.Copies cs), (∀ i, q.boxes.center i = Diagram.Seam.lift M (x (b i))) →
    ∀ order, List.Perm order A.selected.toList →
      (A.readout order A.time A.protectedLevels).Safe gap →
      realizes d q.terms (A.readout order A.time A.protectedLevels)

/-- Invert the grid embedding on its image. The fallback index for other copies
is never read, including when the successful grid is empty. -/
def ofEmbedding [Nonempty α] (e : ↥grid ↪ p.Copies cs) (x : p.Copies cs → ℤ × ℤ)
    (guards : Set ℝ) (center : ∀ i, destination i = Diagram.Seam.lift M (x i))
    (kind : ∀ z, tag (e z).val.1 = z.val.2) (pos : 0 < gap)
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (x i) - intercept n (x j)|)
    (vacant : ∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (x (e z)) - y|)
    (physical : Physical tag e x guards q n d gap realizes) :
    p.Readout tag cs q n d gap realizes grid := by
  let index := Function.extend e Subtype.val (fun i ↦ (Classical.arbitrary α, tag i.val.1))
  have inv (z) : index (e z) = z.val := e.injective.extend_apply _ _ z
  refine ⟨markers tag e x n guards, pos, x, center, fun _ ↦ rfl, fun _ ↦ rfl, index, ?_, ?_,
    fun i _ j _ ↦ apart i j, ?_, physical⟩
  · change Set.BijOn index ↑(grid.attach.map e) ↑grid
    rw [Finset.coe_map, Finset.coe_attach, ← Set.bijOn_comp_iff e.injective.injOn,
      show index ∘ e = Subtype.val from funext inv]
    exact ⟨fun z _ ↦ z.property, Subtype.val_injective.injOn,
      fun z hz ↦ ⟨⟨z, hz⟩, trivial, rfl⟩⟩
  · intro i hi
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hi
    rw [inv, kind]
  intro i hi y hy
  rcases hy with hy | hy
  · obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hi
    exact vacant z y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact apart i j (fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi))

/-- The chronological branch and terminal cuts yield the candidate labels in
diagonal order, with the same gap in the live inventory of the actual frame. -/
theorem start_of_embedding {β : Type*} {f g : β → Bool} {u : List β} {a H width x₀ : ℝ}
    {cuts : List ℝ} {k l : ℕ} {seam : List Bool → Seam M} {h : List Bool}
    (e : ↥(candidateGrid f g a H width x₀ cuts k l u) ↪ p.Copies (branchCuts seam h ++ cs))
    (x : p.Copies (branchCuts seam h ++ cs) → ℤ × ℤ) (guards : Set ℝ)
    (center : ∀ i, destination i = Diagram.Seam.lift M (x i))
    (kind : ∀ z, tag (e z).val.1 = z.val.2) (pos : 0 < gap)
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (x i) - intercept n (x j)|)
    (vacant : ∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (x (e z)) - y|)
    (physical : Physical tag e x guards ((p.node seam h).follow cs) n d gap realizes) :
    ∃ xs, CandidateLabels f g a H width x₀ cuts k l u xs ∧
      Projected.live realizes gap d ((p.node seam h).follow cs).terms xs := by
  have : Nonempty (ℕ × Fin (abscissas x₀ cuts).length) :=
    ⟨0, ⟨0, by rw [length_abscissas]; positivity⟩⟩
  exact (ofEmbedding e x guards center kind pos apart vacant physical).start

end StatMech.Tiles.Diagram.BoxFrame.Readout
