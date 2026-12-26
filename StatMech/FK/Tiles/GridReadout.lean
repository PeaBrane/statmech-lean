module

public import StatMech.FK.Tiles.CenterTrace
public import StatMech.FK.Tiles.PlaneInventory

/-!
# Reading the inventory from actual surviving boxes

The markers are indexed by the two original prefixes and reflection bits only for
cuts on the path. The label is the original prefix. The projection is computed from
the integer lift of the actual box center, with a common slack for sorting. A match
of the selected histories to the ideal grid and the interpretation of the sorted
exterior as a physical state are still needed.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame
open Fold Inventory
open StatMech.Tiles.Diagram.Seam

variable {M : ℕ} {p q : BoxFrame M} {n d : ℕ} {gap : ℝ}
  {realizes : ℕ → Comb M → Projected → Prop}

/-- Only surviving copies of the original boxes, indexed chronologically. -/
abbrev Copies (p : BoxFrame M) (cs : List (Seam M × Bool)) :=
  History p.boxes.center (fun i ↦ Retains (cs.get i))
    (fun i ↦ mirrorTile (cs.get i).1.1 (cs.get i).1.2)

/-- Final torus center of the indicated survivor. -/
def destination {cs : List (Seam M × Bool)} (z : p.Copies cs) : Tile M :=
  applyMirrors z.val.2 (fun i ↦ mirrorTile (cs.get i).1.1 (cs.get i).1.2)
    (p.boxes.center z.val.1)

/-- The center offset of half a step cancels in the diagonal time. -/
def intercept (n : ℕ) (x : ℤ × ℤ) : ℝ := ((x.2 : ℝ) - x.1) / n

/-- A geometric readout before choosing any order. In particular the diagonal
separation test is on the lifted lattice positions. The realization rule only
has to handle safe orders that enumerate the selected physical boxes. -/
structure Readout (p : BoxFrame M) (tag : p.ι → Bool) (cs : List (Seam M × Bool))
    (q : BoxFrame M) (n d : ℕ) (gap : ℝ) (realizes : ℕ → Comb M → Projected → Prop)
    {α : Type} (grid : Finset (α × Bool)) where
  boxes : Projected.Markers (p.Copies cs)
  pos : 0 < gap
  lift : p.Copies cs → ℤ × ℤ
  center : ∀ i, destination i = Diagram.Seam.lift M (lift i)
  time : ∀ i, boxes.time i = intercept n (lift i)
  origin : ∀ i, boxes.tag i = tag i.val.1
  index : p.Copies cs → α × Bool
  matched : Set.BijOn index ↑boxes.selected ↑grid
  kind : ∀ i ∈ boxes.selected, (index i).2 = tag i.val.1
  apart : ∀ i ∈ boxes.selected, ∀ j ∈ boxes.selected, i ≠ j →
    2 * gap < |intercept n (lift i) - intercept n (lift j)|
  vacant : ∀ i ∈ boxes.selected, ∀ y ∈ boxes.protectedLevels,
    2 * gap < |intercept n (lift i) - y|
  physical : ∀ (e : q.ι ≃ p.Copies cs), (∀ i, q.boxes.center i = Diagram.Seam.lift M (lift (e i))) →
    ∀ order, List.Perm order boxes.selected.toList →
      (boxes.readout order boxes.time boxes.protectedLevels).Safe gap →
      realizes d q.terms (boxes.readout order boxes.time boxes.protectedLevels)

/-- The geometric match with the selected grid gives the exact live list at
the final frame, in projection order, including repeated labels. -/
theorem Readout.start {α : Type*} {f g : α → Bool} {u : List α} {a H width x₀ : ℝ}
    {cuts : List ℝ} {k l : ℕ} {tag : p.ι → Bool} {seam : List Bool → Seam M}
    {h : List Bool} {cs : List (Seam M × Bool)}
    (z : p.Readout tag (branchCuts seam h ++ cs) ((p.node seam h).follow cs) n d gap
      realizes (candidateGrid f g a H width x₀ cuts k l u)) :
    ∃ xs, CandidateLabels f g a H width x₀ cuts k l u xs ∧
      Projected.live realizes gap d ((p.node seam h).follow cs).terms xs := by
  obtain ⟨order, ho⟩ := Projected.Markers.exists_stable_of_margins (A := z.boxes) z.pos
    (fun i hi ↦ ⟨fun j hj hn ↦ by rw [z.time, z.time]; exact z.apart i hi j hj hn,
      fun y hy ↦ by rw [z.time]; exact z.vacant i hi y hy⟩)
  obtain ⟨e, he⟩ := p.trace_node_follow seam h cs
  have hs := z.physical e (fun i ↦ (he i).trans (z.center _)) order ho.perm ho.nominal
  exact ⟨_, ho.candidate_live_of_bijOn (z.boxes.unrounded z.pos) z.index z.matched
    (fun i hi ↦ (z.origin i).trans (z.kind i hi).symm) hs⟩

end StatMech.Tiles.Diagram.BoxFrame
