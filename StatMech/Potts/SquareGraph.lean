module

public import StatMech.Potts.SquareBox
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Unordered bonds of the free square box

The adjacency predicate agrees with `PottsContinuity.squareLattice` in
`PottsContinuity/Frozen/Defs.lean` (PottsContinuity-lean, f458b19, Apache-2.0).
We construct the graph locally and use `edge_iff` to justify forgetting the orientation.
Both endpoints belong to the box, so no bonds to exterior sites enter the equivalence.
-/

@[expose] public section
namespace StatMech.ThreeState.SquareBox

/-- The nearest-neighbor graph on the integer square lattice. -/
def squareLattice : SimpleGraph (ℤ × ℤ) where
  Adj x y := |x.1 - y.1| + |x.2 - y.2| = 1
  symm := by
    constructor
    intro x y
    rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]
    exact id
  loopless := by
    constructor
    intro x
    simp

theorem forward_adj {x y : ℤ × ℤ} (h : Forward x y) : squareLattice.Adj x y := by
  change |x.1 - y.1| + |x.2 - y.2| = 1
  simp only [Forward, abs_eq_max_neg] at *
  omega

/-- Each undirected edge of the induced graph has a unique east or north orientation. -/
noncomputable def edgeEquiv (r : ℕ) :
    Edge r ≃ (squareLattice.induce (box r : Set (ℤ × ℤ))).edgeSet := by
  refine Equiv.ofBijective (fun e ↦ ⟨s(e.1.1, e.1.2), forward_adj e.2⟩) ?_
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨p, hp⟩
  induction p using Sym2.ind with
  | h x y =>
    refine (existsUnique_congr ?_).mpr ((edge_iff (r := r) x y).mpr hp)
    intro e
    exact Subtype.ext_iff.trans Sym2.eq_iff

@[simp] theorem edgeEquiv_val (r : ℕ) (e : Edge r) :
    (edgeEquiv r e).val = s(e.1.1, e.1.2) := rfl

end StatMech.ThreeState.SquareBox
