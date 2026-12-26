module

public import StatMech.FK.Tiles.DuplicateBoxes
public import StatMech.FK.Tiles.SplitBoxes
public import StatMech.FK.Tiles.StencilBoxes
public import StatMech.FK.Tiles.TerminalRun

/-!
# Recursive cuts of the actual stencil

Start with the two independently varying boxes of a stencil. At each clear seam keep
the boxes on one side, freeze the others and form the independent mirror product.
The two resulting combinations are again represented by boxes. No factorization data
are needed at later cuts.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.Diagram

/-- A combination and its representation by independently varying boxes. -/
structure BoxFrame (M : ℕ) where
  ι : Type
  [fin : Fintype ι]
  boxes : Boxes M ι
  terms : Comb M
  perm : terms.Perm boxes.terms

namespace BoxFrame

attribute [instance] fin

variable {M : ℕ}

/-- The original combination in its given order. -/
def stencil (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) :
    BoxFrame M :=
  let h := stencil_boxes D lam v l m a b
  { ι := Bool
    boxes := h.choose
    terms := D.stencilTerms lam v l m a b
    perm := h.choose_spec.2.2 }

variable (p : BoxFrame M)

/-- The seam specified by the schedule, including the choice of the torus half. -/
abbrev Seam (M : ℕ) := Bool × ZMod M

/-- Conditions at one geometric cut. -/
def Clear (r : ℕ) (s : Seam M) : Prop :=
  p.boxes.Margin r s.1 s.2 ∧ ∀ q ∈ p.terms, q.2.Clear r s.1 s.2

/-- False selects the first child, the product of the half with its mirror. -/
def child (s : Seam M) (right : Bool) : BoxFrame M :=
  if right then
    let q := p.boxes.restrict fun i ↦ ¬p.boxes.inside s.1 s.2 i
    { ι := _ ⊕ _
      boxes := q.double false s.1 s.2
      terms := (q.terms.reflect s.1 s.2).join s.1 s.2 q.terms
      perm := (q.double_terms false s.1 s.2).symm }
  else
    let q := p.boxes.restrict (p.boxes.inside s.1 s.2)
    { ι := _ ⊕ _
      boxes := q.double true s.1 s.2
      terms := q.terms.join s.1 s.2 (q.terms.reflect s.1 s.2)
      perm := (q.double_terms true s.1 s.2).symm }

variable {p} {r : ℕ} {s : Seam M}

/-- Both products can be used directly for the next axis cut. -/
theorem Clear.axis (h : p.Clear r s) :
    Axis r p.terms (p.child s false).terms (p.child s true).terms :=
  p.boxes.split_axis h.1 p.perm h.2

/-- Follow a history in the preliminary menu, with the latest choice first. -/
def node (root : BoxFrame M) (cut : List Bool → Seam M) : List Bool → BoxFrame M
  | [] => root
  | side :: h => (node root cut h).child (cut h) side

/-- Follow the retained branch of the remaining folds in chronological order. -/
def follow (p : BoxFrame M) (cuts : List (Seam M × Bool)) : BoxFrame M :=
  cuts.foldl (fun q c ↦ q.child c.1 c.2) p

/-- The geometric seams are clear, and every discarded child is a permissible leaf. -/
def Free (r : ℕ) (empty : Comb M → Prop) (p : BoxFrame M) : List (Seam M × Bool) → Prop
  | [] => True
  | (s, side) :: cs => p.Clear r s ∧ empty (p.child s (!side)).terms ∧
    Free r empty (p.child s side) cs

/-- Terminal folds require only clear seams and terminal data at the actual children. -/
theorem terminal {d : ℕ} {live : ℕ → Comb M → List Bool → Prop}
    {cs : List (Seam M × Bool)} {xs : List Bool}
    (h : Free r (fun N ↦ live d N []) p cs) (e : live d (p.follow cs).terms xs) :
    TerminalRun r d live cs.length p.terms xs := by
  induction cs generalizing p with
  | nil => exact .done e
  | cons c cs ih =>
    rcases c with ⟨s, side⟩
    obtain ⟨hc, he, hq⟩ := h
    cases side
    · exact .left hc.axis he (ih hq e)
    · exact .right hc.axis he (ih hq e)

end BoxFrame
end StatMech.Tiles.Diagram
