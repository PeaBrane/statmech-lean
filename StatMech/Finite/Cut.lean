module

public import StatMech.Finite.Bonds

/-! Edge cuts retain the labels of parallel edges and exclude loops. -/
@[expose] public section
open Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- Edges with exactly one endpoint in the shore A. -/
def cut (A : Finset V) : Finset E :=
  univ.filter (fun e ↦ decide (G.src e ∈ A) ≠ decide (G.dst e ∈ A))

theorem mem_cut {A : Finset V} {e : E} :
    e ∈ G.cut A ↔ decide (G.src e ∈ A) ≠ decide (G.dst e ∈ A) := by
  simp only [cut, mem_filter, mem_univ, true_and]

end StatMech.Network
