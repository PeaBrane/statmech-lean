module

public import StatMech.Potts.OpenComponents
public import Mathlib.Topology.Constructions

/-!
# Increasing open connection events

Bond configurations carry the product topology and pointwise order. A finite walk witnesses
reachability even if the ambient graph is infinite.
-/

public section

open Filter Topology

namespace StatMech.Network

variable {V : Type} (G : SimpleGraph V)

/-- Keeping the bonds of one witnessing walk open suffices to preserve reachability. -/
theorem isOpen_reachable (x y : V) :
    IsOpen {ω : G.edgeSet → Bool | (openGraph G ω).Reachable x y} := by
  apply isOpen_iff_eventually.mpr
  rintro ω ⟨w⟩
  change ∀ᶠ η in 𝓝 ω, (openGraph G η).Reachable x y
  induction w with
  | nil => exact Eventually.of_forall fun _ ↦ .rfl
  | @cons a b _ h _ ih =>
    obtain ⟨⟨he, hω⟩, hne⟩ := h
    have hc : Continuous (fun η : G.edgeSet → Bool ↦ η ⟨s(a, b), he⟩) := continuous_apply _
    have ho := (isOpen_discrete ({true} : Set Bool)).preimage hc
    filter_upwards [ho.eventually_mem hω, ih] with η hη htail
    have hstep : (openGraph G η).Adj a b := ⟨⟨he, hη⟩, hne⟩
    exact hstep.reachable.trans htail

/-- Opening additional bonds preserves every connection. -/
theorem isUpperSet_reachable (x y : V) :
    IsUpperSet {ω : G.edgeSet → Bool | (openGraph G ω).Reachable x y} := by
  intro ω η hle h
  refine SimpleGraph.Reachable.mono ?_ h
  apply SimpleGraph.fromEdgeSet_mono
  rintro e ⟨he, hω⟩
  exact ⟨he, Bool.eq_true_of_true_le (hω.symm.le.trans (hle ⟨e, he⟩))⟩

variable {n : ℕ} (B : Setoid (Fin n)) (x : Fin n → V)

/-- All pairs in each block are connected. Distinct blocks may share a component. -/
theorem isOpen_connections :
    IsOpen {ω : G.edgeSet → Bool | ∀ i j, B i j → (openGraph G ω).Reachable (x i) (x j)} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_reachable G (x i) (x j)

/-- The block connection event is increasing because it allows extra mergers. -/
theorem isUpperSet_connections :
    IsUpperSet {ω : G.edgeSet → Bool | ∀ i j, B i j → (openGraph G ω).Reachable (x i) (x j)} := by
  intro ω η hle h i j hij
  exact isUpperSet_reachable G (x i) (x j) hle (h i j hij)

end StatMech.Network
