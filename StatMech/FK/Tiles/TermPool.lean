module

public import StatMech.FK.Tiles.FixedProducts

/-!
# A finite collection of possible summands at fixed mesh

An exterior restriction can select different sublists of assignments on different
tori. Keep every possible summand with its coefficient and bound the length of
the list. This allows repetitions and does not identify the retained assignments
from the value of a combination.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles
open Diagram

/-- Unused variables may be set to zero without changing the coefficient. -/
def Diagram.BoxFrame.UnitDefault {M : ℕ} (p : BoxFrame M) : Prop :=
  ∀ i, p.boxes.coeff i 0 = 1

namespace PlaneTrace
variable {L : ℕ → ℕ} {N : ∀ j, Comb (L j)}

/-- All terms on a tail come from finitely many fixed drawings. -/
structure TermPool (N : ∀ j, Comb (L j)) where
  ι : Type
  [finite : Finite ι]
  coeff : ι → ℂ
  term : ι → ∀ j, Diagram (L j)
  ports : ι → Finset Port
  fixed : ∀ i, FixedData (term i) (ports i)
  bound : ℕ
  size : ∀ᶠ j in atTop, (N j).length ≤ bound
  cover : ∀ᶠ j in atTop, ∀ z ∈ N j, ∃ i, z = (coeff i, term i j)

attribute [instance] TermPool.finite

/-- A fixed sum needs no additional candidates. -/
def FixedSum.pool (h : FixedSum N) : TermPool N where
  ι := Fin h.size
  coeff := h.coeff
  term := h.term
  ports := h.ports
  fixed := h.fixed
  bound := h.size
  size := by
    filter_upwards [h.terms] with j hj
    rw [hj.length_eq, List.length_ofFn]
  cover := by
    filter_upwards [h.terms] with j hj z hz
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (hj.mem_iff.mp hz)
    exact ⟨i, hi.symm⟩

end PlaneTrace
end StatMech.Tiles
