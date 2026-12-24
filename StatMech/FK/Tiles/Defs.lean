module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-!
# Tile diagrams on a torus

The six-vertex representation of the critical FK model with `√q = 2 cos lam`, on the tiles of a
finite torus, with the data used for wires and spin fields: walls, strings and marked steps. The
definitions follow the preprint *Square-lattice FK interfaces and nested loops for `1 ≤ q < 4`*,
Section 9.3, and the note [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).

* `Diagram.value`: the sum over all arrows.
* `Diagram.reflect`, `Diagram.join`: mirror images, and two diagrams glued along an axis cut.
* `Diagram.twoPaths`, `Diagram.stencil`: two primitives with their strings, and their mixed
  difference.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

/-- The unit squares of a torus. The square `(x, y)` has the lower left corner `(x, y)`, and corners
are named in the same way. -/
abbrev Tile (M : ℕ) := ZMod M × ZMod M

/-- A tile with one of its sides: `0` east, `1` north, `2` west, `3` south. -/
abbrev Flag (M : ℕ) := Tile M × Fin 4

def dir : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

def move (t : Tile M) (a b : ℤ) : Tile M := (t.1 + (a : ZMod M), t.2 + (b : ZMod M))

/-- The same side, seen from the other tile. -/
def opp (f : Flag M) : Flag M := (move f.1 (dir f.2).1 (dir f.2).2, f.2 + 2)

/-- The flag `k` steps further along the line of its side, with the tiles on the left. -/
def along (f : Flag M) (k : ℤ) : Flag M :=
  (move f.1 (k * (dir (f.2 + 1)).1) (k * (dir (f.2 + 1)).2), f.2)

/-- The two switches of a tile: east-north and west-south, or north-west and south-east. -/
def partner (s : Bool) (d : Fin 4) : Fin 4 := if (d.val % 2 = 0) = (s = false) then d + 1 else d + 3

/-- The quarter turn of a strand which enters by the side `d`: `1` left, `-1` right. -/
def turn (s : Bool) (d : Fin 4) : ℤ := if partner s d = d + 1 then -1 else 1

def switchWeight (lam : ℝ) : ℝ := sin (lam / 2) / sin lam

/-- The weight of the arrows `c` on the sides of a tile, where `c d = true` if the arrow leaves
through `d`: the sum over both switches in the winding expansion with the sign `s`. -/
def tileWeight (s lam : ℝ) (c : Fin 4 → Bool) : ℂ :=
  switchWeight lam * ∑ σ : Bool, if ∀ d, c (partner σ d) = !c d then
    Complex.exp (Complex.I * (s * lam / 4 * ∑ d, if c d then 0 else (turn σ d : ℝ) : ℝ)) else 0

/-- A diagram. A wall side is cut, and strands end there. The factor of a wall depends on `base` and
`high`. `string f` is the angle of the strings along the side `f`, positive if the arrow out of `f`
points to the left of the string. At a marked step, `source f = some (b, z)`, both arrows leave
their tiles (`b = true`) or both enter them (`b = false`), and the factor is `exp (i z)`. -/
structure Diagram (M : ℕ) where
  wall : Flag M → Bool
  base : Flag M → ℝ
  high : Flag M → Bool
  string : Flag M → ℝ
  source : Flag M → Option (Bool × ℝ)

namespace Diagram

variable (lam : ℝ) (r : ℕ) (D : Diagram M)

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The phase of a wall side, with `Δ = π / (2 lam) - 3 / 2`. -/
def phase (f : Flag M) : ℝ := lam * (D.base f + if D.high f then π / (2 * lam) - 3 / 2 else 0)

/-- The factor of a flag, for the arrow `b`. The two flags of an inner side share its factor. -/
def sideWeight (f : Flag M) (b : Bool) : ℂ :=
  if D.wall f then ((2 * sin lam) ^ (-(1 / 2) : ℝ) : ℝ) *
    Complex.exp (Complex.I * (-sign b * D.phase lam f : ℝ))
  else match D.source f with
    | none => Complex.exp (Complex.I * (sign b * D.string f / 2 : ℝ))
    | some s => Complex.exp (Complex.I * (s.2 / 2 : ℝ))

def Fits (c : Flag M → Bool) : Prop := ∀ f, D.wall f = false →
  match D.source f with
  | none => c (opp f) = !c f
  | some s => c f = s.1

/-- **The value of a diagram**: the sum over all arrows. -/
def value : ℂ := ∑ c : Flag M → Bool, if D.Fits c then
  (∏ t : Tile M, tileWeight 1 lam fun d ↦ c (t, d)) * ∏ f, D.sideWeight lam f (c f) else 0

/-- The side which leaves the wall at the corner after `f`. -/
def stem (f : Flag M) : Flag M := ((along f 1).1, f.2 + 3)

/-- The drop of the base at a mark, with the strings that leave there. -/
def drop (f : Flag M) : ℝ := D.base f - D.base (along f 1) - D.string (stem f) / lam

/-- The side which starts at the corner `v` in the direction `a`, with its left on the outside. -/
def sideAt (v : Tile M) (a : Fin 4) : Flag M :=
  ![((v.1, v.2 - 1), 1), (v, 2), ((v.1 - 1, v.2), 3), ((v.1 - 1, v.2 - 1), 0)] a

/-- The total angle of the strings which start at a corner. -/
def charge (v : Tile M) : ℝ := ∑ a, D.string (sideAt v a)

/-- A distant point: a corner with a charge, away from the walls and the marked steps. -/
def Point (v : Tile M) : Prop :=
  D.charge v ≠ 0 ∧ ∀ a, D.wall (sideAt v a) = false ∧ D.source (sideAt v a) = none

/-- The absolute weight of an arc over a mark with the drop `δ`. -/
def arcWeight (δ : ℝ) : ℝ := |cos ((δ - 1 / 2) * lam)| / sin lam

def Near (R : ℕ) (t u : Tile M) : Prop := ∃ a b : ℤ, |a| ≤ R ∧ |b| ≤ R ∧ u = move t a b

/-! ### Reflection at an axis cut -/

/-- The tile is in the half `k ≤ x < k + M / 2` of the torus, or `k ≤ y < k + M / 2`. -/
def Half (axis : Bool) (k : ZMod M) (t : Tile M) : Prop :=
  ((if axis then t.2 else t.1) - k).val < M / 2

/-- The mirror image of a flag. It exchanges the two halves. -/
def mirror (axis : Bool) (k : ZMod M) (f : Flag M) : Flag M :=
  if axis then ((f.1.1, 2 * k - 1 - f.1.2), ![0, 3, 2, 1] f.2)
  else ((2 * k - 1 - f.1.1, f.1.2), ![2, 1, 0, 3] f.2)

/-- The mirror image, conjugated and with all arrows reversed. -/
def reflect (axis : Bool) (k : ZMod M) : Diagram M where
  wall f := D.wall (mirror axis k f)
  base f := D.base (mirror axis k f)
  high f := D.high (mirror axis k f)
  string f := D.string (mirror axis k f)
  source f := (D.source (mirror axis k f)).map fun s ↦ (!s.1, -s.2)

/-- `A` in the half and `B` in the other half. -/
def join (axis : Bool) (k : ZMod M) (A B : Diagram M) : Diagram M where
  wall f := if Half axis k f.1 then A.wall f else B.wall f
  base f := if Half axis k f.1 then A.base f else B.base f
  high f := if Half axis k f.1 then A.high f else B.high f
  string f := if Half axis k f.1 then A.string f else B.string f
  source f := if Half axis k f.1 then A.source f else B.source f

/-- The two sides of `f` are in different halves. -/
def OnCut (axis : Bool) (k : ZMod M) (f : Flag M) : Prop :=
  ¬(Half axis k f.1 ↔ Half axis k (opp f).1)

/-- Nothing is within distance `4 r` of the cut, apart from strings which cross it. No string runs
along the cut. -/
structure Clear (axis : Bool) (k : ZMod M) : Prop where
  string : ∀ f, OnCut axis k f → D.string f = 0
  flag : ∀ f g, OnCut axis k g → Near (4 * r + 1) g.1 f.1 → D.wall f = false ∧ D.source f = none
  point : ∀ v g, OnCut axis k g → Near (4 * r + 1) g.1 v → ¬D.Point v

/-- A finite linear combination of diagrams. -/
abbrev Comb (M : ℕ) := List (ℂ × Diagram M)

def Comb.value (N : Comb M) : ℂ := (N.map fun p ↦ p.1 * p.2.value lam).sum

def Comb.reflect (axis : Bool) (k : ZMod M) (N : Comb M) : Comb M :=
  N.map fun p ↦ (starRingEnd ℂ p.1, p.2.reflect axis k)

def Comb.join (axis : Bool) (k : ZMod M) (A B : Comb M) : Comb M :=
  (A ×ˢ B).map fun p ↦ (p.1.1 * p.2.1, Diagram.join axis k p.1.2 p.2.2)

/-! ### Primitives and their differences -/

/-- The end of a path of sides from the corner `v`. A step is a number of quarter turns, so that the
tangent angle has a continuous choice. -/
def pathEnd (v : Tile M) (l : List ℤ) : Tile M :=
  l.foldl (fun w a ↦ move w (dir (a : ZMod 4)).1 (dir (a : ZMod 4)).2) v

/-- A string of angle `θ` along a path. -/
def pathString (θ : ℝ) : Tile M → List ℤ → Flag M → ℝ
  | _, [], _ => 0
  | v, a :: l, f => (if f = sideAt v (a : ZMod 4) then θ else 0) -
      (if f = opp (sideAt v (a : ZMod 4)) then θ else 0) + pathString θ (pathEnd v [a]) l f

/-- The path `l` from `v` carries the string `K(Q)`, `Q = -exp (i lam)`, and the step `a` after it
is marked. -/
def mark (v : Tile M) (l : List ℤ) (a : ℤ) : Diagram M :=
  let e := sideAt (pathEnd v l) (a : ZMod 4)
  { D with
    string := fun f ↦ D.string f + pathString (lam + π) v l f
    source := fun f ↦ if f = e ∨ f = opp e then some (false, lam * a / 2) else D.source f }

/-- The diagram with two primitives, along the paths `l` and `m` from `v`: the sum over the marked
step of each. -/
def twoPaths (v : Tile M) (l m : List ℤ) : ℂ := ∑ i : Fin l.length, ∑ j : Fin m.length,
  ((D.mark lam v (l.take i) l[i]).mark lam v (m.take j) m[j]).value lam

/-- The stencil (2.4) of the note: `δ₁ + i δ₂` at the end of `l`, and a simple difference at the end
of `m`. Each is a difference over two steps. The step `a 0` goes east and `a 1` goes north, up to
full turns. -/
def stencil (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) : ℂ :=
  ∑ e : Fin 2, Complex.I ^ (e : ℕ) *
    (D.twoPaths lam v (l ++ [a e, a e]) (m ++ [b, b]) - D.twoPaths lam v l (m ++ [b, b]) -
      D.twoPaths lam v (l ++ [a e, a e]) m + D.twoPaths lam v l m)

/-- The eight terms. Each marked step is one of the last two of its path, and the strings before it
are complete. -/
def stencilTerms (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) : Comb M :=
  (List.finRange 2).flatMap fun e : Fin 2 ↦ (List.finRange 2).flatMap fun i : Fin 2 ↦
    (List.finRange 2).map fun j : Fin 2 ↦
    (Complex.I ^ (e : ℕ), (D.mark lam v (l ++ List.replicate (i : ℕ) (a e)) (a e)).mark lam v
      (m ++ List.replicate (j : ℕ) b) b)

/-- The sum over the marked step of one path. -/
def onePath (v : Tile M) (l : List ℤ) : ℂ :=
  ∑ i : Fin l.length, (D.mark lam v (l.take i) l[i]).value lam

/-- The diagram without data. -/
def empty (M : ℕ) : Diagram M := ⟨fun _ ↦ false, 0, fun _ ↦ false, 0, fun _ ↦ none⟩

end Diagram
end StatMech.Tiles
