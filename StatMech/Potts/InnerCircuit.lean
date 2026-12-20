module

public import StatMech.Potts.ExteriorTarget

/-!
# Global neutrality from the inner circuit connection

The geometric input concerns only marked components reaching the inner boundary and
paths from the central set to the exterior target. The charge argument works on any
finite network.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E I J C : Type*} [Fintype V] [Fintype I] [Fintype J] [CommRing C]
  (G : Network V E) {A Ein Eout : Finset E} {boundary B : Set V}
  {x : I → V} {a : I → C} {y : J → V} {b : J → C} {k : C}

/-- Restoring all edges keeps the exterior word's charge on the cluster of the target. -/
theorem exteriorTarget_full_charge {v : V} (hv : v ∈ G.exteriorTarget Eout y b k A)
    (c : G.Cluster A) :
    fiberCharge (G.block A ∘ y) b c = if G.block A v = c then k else 0 := by
  have hsub : A ∩ Eout ⊆ A := inter_subset_left
  have hv' : v ∈ G.exteriorTarget A y b k (A ∩ Eout) := by
    rw [exteriorTarget, Finset.inter_eq_left.mpr hsub]
    exact hv
  have h := (G.exteriorTarget_mono A y b k hsub hv').2
  rw [inter_self] at h
  exact h c

/-- The inner circuit joins every escaping marked component to each path witnessing `J`.
Together with `X` and opposite total charges, this implies global neutrality. -/
theorem neutral_of_innerCircuit (hX : G.interiorNeutral x a Ein boundary A)
    (hJ : G.hitsExteriorTarget Eout y b k B A) (htotal : ∑ i, a i = -k)
    (hjoin : ∀ i, (∃ z ∈ boundary, G.Linked (A ∩ Ein) (x i) z) →
      ∀ v ∈ G.exteriorTarget Eout y b k A, (∃ u ∈ B, G.Linked A u v) → G.Linked A (x i) v) :
    ∀ c : G.Cluster A, fiberCharge (G.block A ∘ x) a c + fiberCharge (G.block A ∘ y) b c = 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := hJ
  have hzero (c : G.Cluster A) (hc : G.block A v ≠ c) : fiberCharge (G.block A ∘ x) a c = 0 := by
    have hsub : A ∩ Ein ⊆ A := inter_subset_left
    rw [G.fiberCharge_coarsen hsub]
    refine sum_eq_zero fun d hd ↦ ?_
    by_cases hi : ∃ i, G.block (A ∩ Ein) (x i) = d
    · obtain ⟨i, rfl⟩ := hi
      refine hX _ fun z hz he ↦ hc ?_
      have hlink := hjoin i ⟨z, hz, he.symm⟩ v hv ⟨u, hu, huv⟩
      exact (Eq.symm hlink).trans (mem_filter.mp hd).2
    push Not at hi
    simp [fiberCharge, hi]
  rw [← sum_fiberwise univ (G.block A ∘ x) a] at htotal
  change ∑ c, fiberCharge (G.block A ∘ x) a c = -k at htotal
  rw [sum_eq_single_of_mem (G.block A v) (mem_univ _) (fun c _ hc ↦ hzero c hc.symm)] at htotal
  intro c
  rw [G.exteriorTarget_full_charge hv]
  by_cases hc : G.block A v = c
  · subst c
    simp [htotal]
  simp [hc, hzero c hc]

end StatMech.Network
