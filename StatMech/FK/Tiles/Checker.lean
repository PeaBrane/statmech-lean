module

public import StatMech.FK.Tiles.BondComparison
public import StatMech.FK.Tiles.TagTransport

/-!
# The two checkerboard smoothings

At a flag of the selected colour the strand passes from side i to side i+1. In the absence of walls these
smoothings follow the corners of the two colours. We count loops with their colour attached.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] (D : Diagram M) (h : Even M) (cap : Flag M → Flag M)

/-- The smoothing following corners of colour b. -/
def checker (b : ZMod 2) (t : Tile M) : Bool := decide (colour h (t, 0) ≠ b)

/-- A loop together with its smoothing. -/
def slot (f : Flag M) : ZMod 2 × Finset (Flag M) :=
  (colour h f, D.loopOf cap (checker h (colour h f)) f)

/-- Corners incident to no wall. -/
def vacant : Finset (Tile M) := univ.filter fun v ↦ ∀ a, D.wall (sideAt v a) = false

/-- Initial flags of prescribed pairs in the cap. -/
def forced : Finset (Flag M) :=
  univ.filter fun f ↦ D.wall f ∧ D.high f ∧ D.wall (along f 1) ∧ D.high (along f 1) = false

theorem switched_checker : switched (checker h 0) univ = checker h 1 := by
  funext t
  simp only [switched, mem_univ, ite_true, checker]
  generalize colour h (t, 0) = b
  revert b
  decide

omit [NeZero M] in
theorem pass_checker (f : Flag M) :
    pass (checker h (colour h f)) f = (f.1, f.2 + 1) := by
  have e : ∀ (c : ZMod 2) (i : Fin 4),
      partner (decide (c ≠ c + (i.val : ZMod 2))) i = i + 1 := by decide
  simp only [pass, checker, colour, Fin.val_zero, Nat.cast_zero, add_zero, e]

end StatMech.Tiles.Diagram
