module

public import StatMech.Finite.Bonds
public import OAI.Probability.CriticalZ3.HyperedgeComparison

/-! The cluster quotient of a bond network agrees with open hyperedge paths.
This also covers parallel edges, loops and isolated vertices. -/
@[expose] public section
open OAI.HyperedgeComparison
namespace StatMech.Network

variable {V E : Type*} (G : Network V E)

def endpoints : Hypergraph V E := fun e ↦ {v | v = G.src e ∨ v = G.dst e}

def openBonds [Fintype E] (ω : E → Bool) : Finset E :=
  Finset.univ.filter (fun e ↦ ω e = true)

theorem linked_iff_connected [Fintype E] (ω : E → Bool) (x y : V) :
    G.Linked (openBonds ω) x y ↔ Connected G.endpoints ω ∅ x y := by
  constructor
  · intro h
    have r : Relation.EqvGen (G.step (openBonds ω)) x y := Quotient.exact h
    clear h
    induction r with
    | rel x y hr =>
      obtain ⟨e, he, rfl, rfl⟩ := hr
      exact Relation.ReflTransGen.single
        ⟨e, (Finset.mem_filter.mp he).2, Set.disjoint_empty _, Or.inl rfl, Or.inr rfl⟩
    | refl => exact .refl
    | symm _ _ _ ih => exact connected_symm ih
    | trans _ _ _ _ _ ih hj => exact connected_trans ih hj
  · intro h
    induction h with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨e, ho, _, ha, hb⟩ := hab
      have same (z : V) (hz : z ∈ G.endpoints e) :
          G.block (openBonds ω) z = G.block (openBonds ω) (G.dst e) := by
        rcases hz with rfl | rfl
        · exact G.edge_linked _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ho⟩)
        · rfl
      exact Eq.trans ih ((same a ha).trans (same b hb).symm)

end StatMech.Network
