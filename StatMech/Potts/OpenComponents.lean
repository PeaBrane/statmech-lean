module

public import StatMech.Finite.Bonds
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Open bonds and free connected components

The graph and counting conventions follow `rcOpenGraph` and `rcFreeClusterCount` in
`PottsContinuity/Frozen/Defs.lean` (PottsContinuity-lean, f458b19, Apache-2.0). Here the
simple graph is arbitrary. A bijection identifies the network bonds with its unordered edges.
-/

@[expose] public section
noncomputable section
namespace StatMech.Network

variable {V E E' : Type*} [Fintype E]

/-- Record the indicator of the bond set after relabelling edges by `g`. -/
def configEquiv (g : E ≃ E') : Finset E ≃ (E' → Bool) :=
  Fintype.finsetEquivSet.trans (Set.memEquiv.trans (Equiv.arrowCongr g Equiv.propEquivBool))

@[simp]
theorem configEquiv_apply (g : E ≃ E') (A : Finset E) (e : E) :
    configEquiv g A (g e) = true ↔ e ∈ A := by
  change Equiv.propEquivBool (g.symm (g e) ∈ A) = true ↔ _
  simp [Equiv.propEquivBool]

/-- The Boolean configuration has exactly one true label per open bond. -/
theorem card_configEquiv (g : E ≃ E') (A : Finset E) :
    A.card = Nat.card {e // configEquiv g A e = true} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (g.subtypeEquiv fun e ↦ (configEquiv_apply g A e).symm)

/-- The spanning subgraph of open edges retains all vertices, including isolated ones. -/
def openGraph (G : SimpleGraph V) (ω : G.edgeSet → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true}

variable (N : Network V E) (G : SimpleGraph V) (f : E ≃ G.edgeSet)
variable (hf : ∀ e, (f e).val = s(N.src e, N.dst e))
include hf

theorem openGraph_adj_iff (A : Finset E) (x y : V) :
    (openGraph G (configEquiv f A)).Adj x y ↔ ∃ e ∈ A, s(N.src e, N.dst e) = s(x, y) := by
  rw [openGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h, hω⟩, _⟩
    obtain ⟨e, he⟩ := f.surjective ⟨_, h⟩
    exact ⟨e, (configEquiv_apply f A e).mp (by rw [he]; exact hω),
      (hf e).symm.trans (congrArg Subtype.val he)⟩
  rintro ⟨e, he, hxy⟩
  have hv := (hf e).trans hxy
  have h : s(x, y) ∈ G.edgeSet := by rw [← hv]; exact (f e).property
  refine ⟨⟨h, ?_⟩, (G.mem_edgeSet.mp h).ne⟩
  rw [show (⟨s(x, y), h⟩ : G.edgeSet) = f e from Subtype.ext hv.symm]
  exact (configEquiv_apply f A e).mpr he

/-- Open walks can traverse a bond in either direction. -/
theorem linked_iff_reachable (A : Finset E) (x y : V) :
    N.Linked A x y ↔ (openGraph G (configEquiv f A)).Reachable x y := by
  constructor
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine N.eq_of_compatible A ?_ h
    intro e he
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    exact (N.openGraph_adj_iff G f hf A _ _).mpr ⟨e, he, rfl⟩
  rintro ⟨w⟩
  induction w with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨e, he, hxy⟩ := (N.openGraph_adj_iff G f hf A _ _).mp h
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Eq.trans (N.edge_linked A he) ih
    · exact Eq.trans (Eq.symm (N.edge_linked A he)) ih

/-- Identify the two partitions by sending the block of each vertex to its component. -/
def clusterEquiv (A : Finset E) :
    N.Cluster A ≃ (openGraph G (configEquiv f A)).ConnectedComponent := by
  refine Quot.congrRight (r := (N.components A).r)
    (r' := (openGraph G (configEquiv f A)).Reachable) ?_
  intro x y
  rw [← N.linked_iff_reachable G f hf A]
  exact ⟨Quotient.sound, Quotient.exact⟩

@[simp]
theorem clusterEquiv_block (A : Finset E) (x : V) :
    N.clusterEquiv G f hf A (N.block A x) =
      (openGraph G (configEquiv f A)).connectedComponentMk x := rfl

/-- The network exponent counts all free components of the open graph. -/
theorem count_eq_card_connectedComponent [Fintype V] (A : Finset E) :
    N.count A = Nat.card (openGraph G (configEquiv f A)).ConnectedComponent := by
  rw [count, Fintype.card_eq_nat_card]
  exact Nat.card_congr (N.clusterEquiv G f hf A)

end StatMech.Network
