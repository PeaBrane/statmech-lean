module

public import StatMech.FK.Tiles.ProductCut
public import StatMech.FK.Tiles.CollarBox
public import StatMech.FK.Tiles.Reflected

/-!
# Independently varying stencil boxes

A finite product of local choices is represented with multiplicity, even when distinct
choices have the same value. Moving the choices never changes wall or baseline data.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {ι : Type}

/-- A choice at each centre. A box of arity a has a+1 possible entries. -/
abbrev Assignment (arity : ι → ℕ) := ∀ i, Fin (arity i + 1)

/-- All terms have the same walls, bases and bank colours. The string and source at a
flag only depend on choices whose boxes contain that tile. -/
structure Boxes (M : ℕ) (ι : Type) where
  arity : ι → ℕ
  center : ι → Tile M
  coeff : ∀ i, Fin (arity i + 1) → ℂ
  diagram : Assignment arity → Diagram M
  norm : ∀ i x, ‖coeff i x‖ ≤ 1
  fixed : ∀ x y, (diagram x).wall = (diagram y).wall ∧ (diagram x).base = (diagram y).base ∧
    (diagram x).high = (diagram y).high
  same : ∀ x y (f : Flag M), (∀ i, Near 2 (center i) f.1 → x i = y i) →
    (diagram x).Same (diagram y) f

namespace Boxes

variable (p : Boxes M ι)

/-- A margin for the two steps of a stencil in addition to the seam collar. -/
def Margin (r : ℕ) (a : Bool) (k : ZMod M) : Prop :=
  ∀ i (g : Flag M), OnCut a k g → ¬ Near (4 * r + 1 + 2) g.1 (p.center i)

/-- Assign the default choice to every centre outside the retained side. -/
def extend (S : ι → Prop) (x : Assignment fun i : Subtype S ↦ p.arity i) :
    Assignment p.arity :=
  fun i ↦ if h : S i then x ⟨i, h⟩ else 0

/-- Keep the factors on one side with the other choices frozen. -/
def restrict (S : ι → Prop) : Boxes M (Subtype S) where
  arity i := p.arity i
  center i := p.center i
  coeff i := p.coeff i
  diagram x := p.diagram (p.extend S x)
  norm i := p.norm i
  fixed _ _ := p.fixed _ _
  same x y f h := p.same _ _ f fun i hi ↦ by
    by_cases hs : S i
    · simpa [extend, hs] using h ⟨i, hs⟩ hi
    · simp [extend, hs]

/-- Partition according to the centres. -/
def inside (a : Bool) (k : ZMod M) (i : ι) : Prop := Half a k (p.center i)

variable [Fintype ι]

/-- The full product in an arbitrary enumeration. -/
def terms : Comb M :=
  (univ : Finset (Assignment p.arity)).toList.map fun x ↦
    (∏ i, p.coeff i (x i), p.diagram x)

omit [Fintype ι] in
/-- All members of the family agree along a seam with the stated margin. -/
theorem agree {r : ℕ} {a : Bool} {k : ZMod M} (h : p.Margin r a k)
    (x y : Assignment p.arity) : (p.diagram x).Agree r a k (p.diagram y) := by
  obtain ⟨hw, hb, hh⟩ := p.fixed x y
  refine ⟨hw, hb, hh, fun f g hg hn ↦ (p.same x y f fun i hi ↦ ?_).string⟩
  exact (h i g hg (near_add hn (near_symm hi))).elim

end Boxes
end StatMech.Tiles.Diagram
