module

public import StatMech.FK.Tiles.TipChart

/-!
# Paths in the slit square

A step records the occupied tile, with the checker parity fixed in the
frame of the slit. The two endpoints can be visited in either order.
-/

@[expose] public section
noncomputable section
open Finset Classical Relation
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

variable {M : ℕ}

/-- Steps along signed diagonals, using the actual tile occupations. -/
def Travel (r : ℕ) (b : ZMod 2) (f : Flag M) (A : Finset (Tile M)) (p q : Corner) : Prop :=
  ∃ t, Strip r t ∧ place f t ∈ A ∧
    ((west b t = p ∧ east b t = q) ∨ (west b t = q ∧ east b t = p))

/-- A path from the inner box to the outside of the core. -/
def Escape (r : ℕ) (b : ZMod 2) (f : Flag M) (A : Finset (Tile M)) : Prop :=
  ∃ p q, Core r b p ∧ radius p.1 ≤ r + 1 ∧ 2 * (r : ℤ) - 1 ≤ radius q.1 ∧
    ReflTransGen (Travel r b f A) p q

end StatMech.Tiles.TipChart
