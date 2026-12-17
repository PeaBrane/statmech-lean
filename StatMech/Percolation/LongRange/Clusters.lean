module

public import StatMech.Percolation.LongRange.Main

/-! From the origin event to all clusters in a single configuration. -/
@[expose] public section
open MeasureTheory
namespace Peapods.LongRange

variable {d : ℕ}

/-- Transport a cluster by a lattice symmetry, including a translation. -/
theorem SignedSymmetry.cluster_map (S : SignedSymmetry d) (ω : Config d) (x : Vertex d) :
    S.vertex '' cluster (fun e ↦ ω (S.pair e)) x = cluster ω (S.vertex x) := by
  ext z
  obtain ⟨y, rfl⟩ := S.vertex.surjective z
  simp only [Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  exact OAI.CriticalZ3.rtg_equiv_iff S.vertex (S.adj_map ω) x y

namespace Kernel
variable (K : Kernel d)

/-- The infinite-cluster event has the same probability at each vertex. -/
theorem infiniteAt_eq_origin (hK : K.SignInvariant) (β : ℝ) (x : Vertex d) :
    K.law β (InfiniteAt x) = K.law β (InfiniteAt 0) := by
  let S := SignedSymmetry.translation x
  rw [← law_reindex hK β S (measurableSet_infiniteAt 0)]
  congr 1
  ext ω
  change (cluster ω x).Infinite ↔ (cluster (fun e ↦ ω (S.pair e)) 0).Infinite
  rw [← Set.infinite_image_iff (s := cluster (fun e ↦ ω (S.pair e)) 0)
    S.vertex.injective.injOn, S.cluster_map,
    SignedSymmetry.translation_zero]

/-- Countability lets us choose one full-measure event for all sites. -/
theorem finite_clusters_ae (hK : K.SignInvariant) {β : ℝ} (hθ : K.theta β = 0) :
    ∀ᵐ ω ∂K.law β, ∀ x, (cluster ω x).Finite := by
  have h0 : K.law β (InfiniteAt 0) = 0 := by
    exact (ENNReal.toReal_eq_zero_iff _).mp hθ |>.resolve_right (measure_ne_top _ _)
  apply ae_all_iff.mpr
  intro x
  rw [ae_iff]
  exact (K.infiniteAt_eq_origin hK β x).trans h0

/-- At criticality every component is finite almost surely. -/
theorem critical_finite_clusters_ae (hd : 2 ≤ d) (hK : K.SignInvariant)
    (hPos : 0 < K.J (unitAt 0)) (hT : K.TailSmall) :
    ∀ᵐ ω ∂K.law K.critical, ∀ x, (cluster ω x).Finite :=
  K.finite_clusters_ae hK (K.theta_critical hd hK hPos hT)

end Kernel
end Peapods.LongRange
