module

public import StatMech.FK.Tiles.Defs

/-!
# Strands of a tile diagram, and regular diagrams

A choice of switches cuts the sides of the tiles into strands. This file has the counts of strands
in the bound for one leaf of a reflection scheme, and the assumptions of that bound.

* `Diagram.strands`, `Diagram.loops`, `Diagram.passages`: strands, loops after the wall sides are
  joined in pairs, and large strands which meet a wall or a string or wind around the torus.
* `Diagram.localFactor`: the weights of the small arcs over marks and around tips, and of the small
  loops around distant points.
* `Diagram.Regular`: up to a scale nothing else is near a tip, a mark, a distant point or a marked
  step.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable (lam : ℝ) (r : ℕ) (D : Diagram M)

/-! ### Strands of a choice of switches -/

def Link (σ : Tile M → Bool) (f g : Flag M) : Prop :=
  g = (f.1, partner (σ f.1) f.2) ∨ D.wall f = false ∧ g = opp f

def strand (σ : Tile M → Bool) (f : Flag M) : Finset (Flag M) :=
  univ.filter (Relation.ReflTransGen (D.Link σ) f)

def strands (σ : Tile M → Bool) : Finset (Finset (Flag M)) := univ.image (D.strand σ)

/-- The number of loops if the wall sides are joined in pairs by `cap`. -/
def loops (cap : Flag M → Flag M) (σ : Tile M → Bool) : ℕ := #(univ.image fun f ↦ univ.filter
  (Relation.ReflTransGen (fun g h ↦ D.Link σ g h ∨ D.wall g ∧ h = cap g) f))

/-- The strand has a diameter below `r`. -/
def Small (S : Finset (Flag M)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, ∃ a b : ℤ, |a| < r ∧ |b| < r ∧ g.1 = move f.1 a b

/-- A closed strand that is not contractible on the torus: it crosses one of two fixed lines a
different number of times in the two directions. -/
def Winds (σ : Tile M → Bool) (S : Finset (Flag M)) : Prop :=
  (∀ f ∈ S, D.wall f = false ∧ D.source f = none) ∧ ∃ c : Flag M → Bool,
    (∀ f ∈ S, c (opp f) = !c f ∧ c (f.1, partner (σ f.1) f.2) = !c f) ∧
    (∑ f ∈ S with f.1.1 = 0 ∧ f.2 = 2, sign (c f) ≠ 0 ∨
      ∑ f ∈ S with f.1.2 = 0 ∧ f.2 = 3, sign (c f) ≠ 0)

/-- The number of large strands which end on a wall, cross a string or wind around the torus. -/
def passages (σ : Tile M → Bool) : ℕ := #{S ∈ D.strands σ | ¬Small r S ∧
  ((∃ f ∈ S, D.wall f ∨ D.string f ≠ 0) ∨ D.Winds σ S)}

/-! ### Marks, tips and points -/

/-- The wire colour changes between the wall sides `f` and `along f 1`. -/
def Mark (f : Flag M) : Prop :=
  D.wall f ∧ D.wall (along f 1) ∧ D.high (along f 1) = D.high f

/-- The number of small arcs over the mark after `f`. -/
def arcsOver (σ : Tile M → Bool) (f : Flag M) : ℕ := #{S ∈ D.strands σ | Small r S ∧
  ∃ a b : ℕ, a < r ∧ b < r ∧ along f (-a) ∈ S ∧ along f (b + 1) ∈ S ∧
    D.wall (along f (-a)) ∧ D.wall (along f (b + 1))}

/-- The number of small arcs around tips: both ends are on walls, on different banks. -/
def arcsAtTips (σ : Tile M → Bool) : ℕ := #{S ∈ D.strands σ | Small r S ∧
  ∃ f ∈ S, ∃ g ∈ S, D.wall f ∧ D.wall g ∧ f.2 ≠ g.2}

/-- The number of small loops around a corner. -/
def loopsAround (σ : Tile M → Bool) (v : Tile M) : ℕ := #{S ∈ D.strands σ | Small r S ∧
  (∀ f ∈ S, D.wall f = false ∧ ∃ a b : ℤ, |a| ≤ r ∧ |b| ≤ r ∧ f.1 = move v a b) ∧
    Odd #{k ∈ range (r + 1) | (move v (k : ℕ) (-1), (1 : Fin 4)) ∈ S}}

/-- The product of the local factors. An arc over a mark with weight `0` gives the indicator that
there is no such arc. -/
def localFactor (σ : Tile M → Bool) : ℝ :=
  (∏ f with D.Mark f, arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) *
    (cos lam / sin lam) ^ D.arcsAtTips r σ *
    ∏ v with D.Point v, (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v

/-! ### Regular diagrams -/

/-- The walls are straight fragments. Up to the scale `4 r` nothing else is near a tip, a mark, a
distant point or a marked step. **The strings which leave a mark are complete up to this scale**:
if a marked step is near a mark, the diagram is not regular. -/
structure Regular : Prop where
  even : Even M
  size : 16 * r ≤ M
  pos : 0 < r
  wall_opp : ∀ f, D.wall (opp f) = D.wall f
  source_opp : ∀ f, D.source (opp f) = D.source f
  string_opp : ∀ f, D.string (opp f) = -D.string f
  string_wall : ∀ f, D.wall f → D.string f = 0
  string_source : ∀ f, D.source f ≠ none → D.string f = 0 ∧ D.wall f = false
  /-- Only one fragment is near a wall side. -/
  straight : ∀ f g, D.wall f → D.wall g → Near (4 * r) f.1 g.1 →
    ∃ k : ℤ, |k| ≤ 4 * r + 1 ∧ (g = along f k ∨ g = opp (along f k))
  /-- At most one tip is near a wall side. -/
  long : ∀ f, D.wall f → (∀ k : ℕ, k ≤ 4 * r → D.wall (along f k)) ∨
    ∀ k : ℕ, k ≤ 4 * r → D.wall (along f (-k))
  /-- The gap after a tip is long. -/
  gap : ∀ f, D.wall f → ∀ s ∈ ({1, -1} : Finset ℤ), D.wall (along f s) = false →
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 * r → D.wall (along f (s * k)) = false
  /-- Away from the marks the base is constant and the sides are high and low in turn. -/
  flat : ∀ f, D.wall f → D.wall (along f 1) → ¬D.Mark f →
    D.base (along f 1) = D.base f ∧ D.string (stem f) = 0
  /-- Both banks agree at a tip. -/
  tip : ∀ f, D.wall f → (D.wall (along f 1) = false ∨ D.wall (along f (-1)) = false) →
    D.base (opp f) = D.base f ∧ D.high (opp f) = D.high f
  /-- The corner of the mark is between `f` and `along f 1`, so the range is symmetric. -/
  mark_tip : ∀ f, D.Mark f → ∀ k : ℤ, -(4 * r) < k → k ≤ 4 * r → D.wall (along f k)
  mark_mark : ∀ f, D.Mark f → ∀ k : ℤ, k ≠ 0 → |k| ≤ 4 * r → ¬D.Mark (along f k)
  /-- Strings end at marks, at distant points and at marked steps only. -/
  ends : ∀ v, D.charge v ≠ 0 → D.Point v ∨ (∃ f, D.Mark f ∧ stem f = sideAt v (f.2 + 2)) ∨
    ∃ a, D.source (sideAt v a) ≠ none
  source_far : ∀ f g, D.source f ≠ none → Near (4 * r) f.1 g.1 →
    D.wall g = false ∧ (D.source g ≠ none → g = f ∨ g = opp f)
  /-- These are the tiles in the square of side `8 r` with the centre at the corner `v`. -/
  point_wall : ∀ v g, D.Point v → ∀ a b : ℤ, -(4 * r) ≤ a → a < 4 * r → -(4 * r) ≤ b → b < 4 * r →
    g.1 = move v a b → D.wall g = false ∧ D.source g = none
  point_point : ∀ v w, D.Point v → D.Point w → Near (4 * r) v w → v = w

/-- The caps join a high side to the low side after it. At the marks and tips they are arbitrary. -/
structure Caps (cap : Flag M → Flag M) : Prop where
  wall : ∀ f, D.wall f → D.wall (cap f) ∧ cap (cap f) = f ∧ cap f ≠ f
  next : ∀ f, D.wall f → D.high f → D.wall (along f 1) → D.high (along f 1) = false →
    cap f = along f 1

/-! ## Table 1 -/

end Diagram
end StatMech.Tiles
