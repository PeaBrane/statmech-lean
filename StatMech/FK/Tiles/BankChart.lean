module

public import StatMech.FK.Tiles.DiamondCover
public import StatMech.FK.Tiles.ScreenHub
public import StatMech.FK.Tiles.BankSupport
public import StatMech.FK.Tiles.CheckerNetwork
public import StatMech.FK.Tiles.ResidualDomination
public import StatMech.FK.Separation.Wire

/-!
# The checker half-annulus at a mark

Use the upper half-plane in the frame of the marked flag. A radial path
crosses the induced annulus between radii r+1 and 2r−1. The path criterion
uses ordinary edges. Only the comparison law identifies boundary vertices.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {b : ZMod 2} {t p : ℤ × ℤ}

/-- The corner of the selected diagonal on the left edge. -/
def west (b : ZMod 2) (t : ℤ × ℤ) : ℤ × ℤ :=
  if Primal b t then t else (t.1, t.2 + 1)

/-- The corner of the selected diagonal on the right edge. -/
def east (b : ZMod 2) (t : ℤ × ℤ) : ℤ × ℤ :=
  if Primal b t then (t.1 + 1, t.2 + 1) else (t.1 + 1, t.2)

/-- A signed tile in the part of the bank frame used here. -/
def Strip (r : ℕ) (t : ℤ × ℤ) : Prop :=
  -(2 * (r : ℤ)) ≤ t.1 ∧ t.1 < 2 * r ∧ 0 ≤ t.2 ∧ t.2 < 2 * r

/-- A corner strictly inside the outer half-box, allowing the floor. -/
def Core (r : ℕ) (b : ZMod 2) (p : ℤ × ℤ) : Prop :=
  Primal b p ∧ 0 ≤ p.2 ∧ radius p < 2 * r

/-- Retain all primal corners on and between the two rims. -/
def band (r : ℕ) (b : ZMod 2) : Finset (ℤ × ℤ) :=
  ((Icc (-(2 * (r : ℤ))) (2 * r)) ×ˢ (Icc (0 : ℤ) (2 * r))).filter
    fun p ↦ Core r b p ∧ (r : ℤ) < radius p

theorem mem_band : p ∈ band r b ↔ Core r b p ∧ (r : ℤ) < radius p := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_, h⟩⟩
  simp only [mem_product, mem_Icc]
  simp only [Core, radius, max_lt_iff, abs_lt] at h
  omega

/-- All bonds of the induced graph, including boundary bonds. -/
abbrev Bond (r : ℕ) (b : ZMod 2) :=
  {t : ℤ × ℤ // west b t ∈ band r b ∧ east b t ∈ band r b}

theorem bond_strip (e : Bond r b) : Strip r e.val := by
  have h := (mem_band.mp e.property.1).1
  have k := (mem_band.mp e.property.2).1
  by_cases hp : Primal b e.val <;>
    simp only [Core, radius, west, east, hp, ite_true, ite_false, max_lt_iff, abs_lt] at h k <;>
    unfold Strip <;> omega

instance (r : ℕ) (b : ZMod 2) : Fintype (Bond r b) := by
  let S := (Icc (-(2 * (r : ℤ))) (2 * r)) ×ˢ (Icc (0 : ℤ) (2 * r))
  refine Fintype.ofInjective (fun e : Bond r b ↦ (⟨e.val, ?_⟩ : ↥S)) ?_
  · have := bond_strip e
    simp only [S, mem_product, mem_Icc]
    unfold Strip at this
    omega
  · intro e f eq
    exact Subtype.ext (congrArg (fun x : ↥S ↦ x.val) eq)

/-- The physical crossing graph in signed coordinates. -/
def net (r : ℕ) (b : ZMod 2) : Network ↥(band r b) (Bond r b) where
  src e := ⟨west b e.val, e.property.1⟩
  dst e := ⟨east b e.val, e.property.2⟩

/-- The two rims and the floor. -/
def boundary (r : ℕ) (b : ZMod 2) : Set ↥(band r b) :=
  {z | z.val.2 = 0 ∨ radius z.val = r + 1 ∨ radius z.val = 2 * r - 1}

/-- Radial connection by actual occupied bonds. -/
def crosses (r : ℕ) (b : ZMod 2) (A : Finset (Bond r b)) : Prop :=
  ∃ x y : ↥(band r b), radius x.val = r + 1 ∧ radius y.val = 2 * r - 1 ∧
    (net r b).Linked A x y

/-- The two ends of a physical edge, in either orientation. -/
def Ends {V E : Type} (G : Network V E) (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

/-- If a local vertex has an incident bond then the frame represents it. -/
def Incident {V : Type} (G : Network V (Tile M)) (f : Flag M) (b : ZMod 2) (r : ℕ)
    (u : ℤ × ℤ → V) (p : ℤ × ℤ) : Prop :=
  ∀ e, G.src e = u p ∨ G.dst e = u p →
    ∃ t, Strip r t ∧ e = place f t ∧ (west b t = p ∨ east b t = p)

/-- Interior vertices cannot be joined to other vertices by the caps.
At the floor only one common wire is allowed to have nonlocal incidence. -/
structure Model {V : Type} (G : Network V (Tile M)) (f : Flag M) (b : ZMod 2)
    (r : ℕ) (u : ℤ × ℤ → V) (z : V) : Prop where
  ends : ∀ t, Strip r t → Ends G (place f t) (u (west b t)) (u (east b t))
  inside : ∀ p, Core r b p → 0 < p.2 ∨ u p ≠ z → Incident G f b r u p
  unique : ∀ p, Core r b p → 0 < p.2 → ∀ q, Core r b q → u p = u q → p = q

variable [NeZero M]

/-- Colour class of primal corners in the rotated coordinates. -/
def parity (he : Even M) (f : Flag M) : ZMod 2 := colour he f + 1

/-- Use the west flag of the tile above and to the right of the corner. -/
def vertex (D : Diagram M) (cap : Flag M → Flag M) (he : Even M) (f : Flag M)
    (p : ℤ × ℤ) : D.Loop cap (checker he 0) :=
  D.port cap (checker he 0) (lift f p 2)

/-- The wire at the unpaired side of the mark. -/
def hub (D : Diagram M) (cap : Flag M → Flag M) (he : Even M) (f : Flag M) :
    D.Loop cap (checker he 0) :=
  D.port cap (checker he 0) (if D.high f then f else along f 1)

/-- Inside the displayed panel only bottom edges at height zero are walls. -/
def Panel (D : Diagram M) (f : Flag M) (r : ℕ) : Prop :=
  ∀ t : ℤ × ℤ, |t.1| ≤ 2 * r → 0 ≤ t.2 → t.2 ≤ 2 * r →
    ∀ a, D.wall (lift f t a) ↔ t.2 = 0 ∧ a = 3

/-- The colour identity in a rotated frame. -/
def Colours (he : Even M) (f : Flag M) : Prop :=
  ∀ t : ℤ × ℤ, Primal (parity he f) t ↔ colour he (lift f t 0) = 0

/-- A checker corner on the floor belongs either to the wire through
the mark or to a two-tile loop confined to its incident tiles. -/
def Floor (D : Diagram M) (cap : Flag M → Flag M) (he : Even M) (f : Flag M) (r : ℕ) : Prop :=
  ∀ j : ℤ, |j| < 2 * r → Primal (parity he f) (j, 0) →
    vertex D cap he f (j, 0) = hub D cap he f ∨
      ∀ g, D.port cap (checker he 0) g = vertex D cap he f (j, 0) →
        g.1 = place f (j - 1, 0) ∨ g.1 = place f (j, 0)

end StatMech.Tiles.BankChart
