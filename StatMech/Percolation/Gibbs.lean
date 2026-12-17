module

public import StatMech.Percolation.LongRange.Clusters
public import StatMech.Gibbs.FiniteComponents

/-! A finite-spin consequence of critical long-range percolation. Load this
application explicitly to bring both subjects into the same development. -/
@[expose] public section
open MeasureTheory StatMech.Gibbs
namespace Peapods.LongRange.Kernel

/-- Almost surely at the critical bond parameter, every locally finite finite-spin
interaction whose terms lie inside open components has a unique Gibbs state.
The same disorder event works for all temperatures, without a sign assumption
on the interaction. The thermal inverse temperature is independent of the bond parameter. -/
theorem critical_unique_dlr_ae {d : ℕ} (K : Kernel d) (hd : 2 ≤ d)
    (hK : K.SignInvariant) (hPos : 0 < K.J (unitAt 0)) (hT : K.TailSmall)
    (S E : Type*) [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] [DecidableEq E] :
    ∀ᵐ ω ∂K.law K.critical, ∀ H : Interaction (Vertex d) S E,
      (∀ e, ∀ i ∈ H.support e, ∀ j ∈ H.support e, Connected ω i j) →
      ∀ β : ℝ, ∃! μ, H.IsDLR β μ := by
  filter_upwards [K.critical_finite_clusters_ae hd hK hPos hT] with ω hω
  intro H hs β
  exact H.unique_dlr_of_finite_components β (Connected ω)
    ⟨fun _ ↦ .refl, fun h ↦ connected_symm h, fun h g ↦ Relation.ReflTransGen.trans h g⟩
    hω hs

end Peapods.LongRange.Kernel
