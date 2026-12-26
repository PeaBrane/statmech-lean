module

public import StatMech.FK.Tiles.DiamondCover
public import StatMech.FK.Tiles.PointPadding
public import StatMech.FK.Tiles.ResidualDomination
public import StatMech.FK.Separation.Wire
public import StatMech.Potts.FreeCrossings

/-!
# Induced checker annuli for the distant point test

The law can wire both boundaries together. Crossings are always tested
using the actual occupied edges in the unwired annulus.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.DiamondCover
open Diagram ThreeState.SquareBox

variable {n M : ℕ}

/-- The two rims are included. -/
def annulus (n : ℕ) : Finset (ℤ × ℤ) :=
  (ThreeState.SquareBox.box (2 * n)).filter fun z ↦ (n : ℤ) ≤ radius z

theorem mem_annulus {z : ℤ × ℤ} :
    z ∈ annulus n ↔ (n : ℤ) ≤ radius z ∧ radius z ≤ 2 * n := by
  simp [annulus, ThreeState.SquareBox.box, radius, max_le_iff, abs_le, and_comm, and_assoc]

/-- The full vertex boundary, including sites on either side with a missing neighbor. -/
def boundary (n : ℕ) : Set ↥(annulus n) :=
  {z | ∃ w, Adj z.val w ∧ w ∉ annulus n}

abbrev RingBond (n : ℕ) := Bond (annulus n)

/-- A crossing of the annulus using only sampled edges. -/
def connectedRims (n : ℕ) (A : Finset (RingBond n)) : Prop :=
  ∃ z w : ↥(annulus n), radius z.val = n ∧ radius w.val = 2 * n ∧
    (netOn (annulus n)).Linked A z w

/-- The bond from z to w uses the tile spanned by the diagonal. -/
def chartBond (v : Tile M) (c : ℤ × ℤ) (n : ℕ) (e : RingBond n) : Tile M :=
  project v (label (embed c e.val.1.val) (embed c e.val.2.val))

variable [NeZero M]

/-- West port at the checker corner of the chart. -/
def chartPort (D : Diagram M) (cap : Flag M → Flag M) (he : Even M)
    (v : Tile M) (c : ℤ × ℤ) (n : ℕ) (z : ↥(annulus n)) : D.Loop cap (checker he 0) :=
  D.port cap (checker he 0) (project v (embed c z.val), 2)

/-- Each interior vertex sees exactly the represented edges. Rim-to-rim
edges are allowed and need not be discarded. -/
structure Window {V F : Type} (G : Network V F) (n : ℕ)
    (f : ↥(annulus n) → V) (g : RingBond n → F) : Prop where
  vertices : Function.Injective f
  edges : Function.Injective g
  ends : ∀ e, G.src (g e) = f e.val.2 ∧ G.dst (g e) = f e.val.1
  inside : ∀ z, z ∉ boundary n → ∀ b, G.src b = f z ∨ G.dst b = f z → b ∈ Set.range g

end StatMech.Tiles.DiamondCover
