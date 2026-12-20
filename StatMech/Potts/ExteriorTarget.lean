module

public import StatMech.Potts.Charges

/-!
# Exterior charged targets and interior neutrality

An exterior word determines a target using just the open exterior bonds. A connection
to that target may use all open bonds. Both this event and the interior neutrality
test are increasing, for any choice of the two edge sets and the inner boundary.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E I C : Type*} (G : Network V E) {A D : Finset E}

/-- The cluster containing a given cluster after opening additional edges. -/
def coarsenCluster (h : A ⊆ D) : G.Cluster A → G.Cluster D :=
  Quotient.lift (G.block D) fun _ _ hxy ↦ G.linked_mono A h (Quotient.sound hxy)

variable [Fintype V] [Fintype I] [CommRing C]

/-- The charge of a merged cluster is the sum of its constituent cluster charges. -/
theorem fiberCharge_coarsen (h : A ⊆ D) (x : I → V) (a : I → C) (d : G.Cluster D) :
    fiberCharge (G.block D ∘ x) a d =
      ∑ c with G.coarsenCluster h c = d, fiberCharge (G.block A ∘ x) a c := by
  unfold fiberCharge
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  rfl

variable (Eout : Finset E) (x : I → V) (a : I → C) (k : C)

/-- The unique cluster of nonzero charge, provided its charge is `k`, or the empty set. -/
def exteriorTarget (A : Finset E) : Set V :=
  {v | k ≠ 0 ∧ ∀ c, fiberCharge (G.block (A ∩ Eout) ∘ x) a c =
    if G.block (A ∩ Eout) v = c then k else 0}

/-- For a word of total charge `k`, uniqueness forces the target's charge. -/
theorem mem_exteriorTarget_iff (hk : ∑ i, a i = k) (v : V) :
    v ∈ G.exteriorTarget Eout x a k A ↔
      fiberCharge (G.block (A ∩ Eout) ∘ x) a (G.block (A ∩ Eout) v) ≠ 0 ∧
      ∀ c, G.block (A ∩ Eout) v ≠ c → fiberCharge (G.block (A ∩ Eout) ∘ x) a c = 0 := by
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨by simpa [h] using hne, fun c hc ↦ by rw [h c, ite_eq_right hc]⟩
  rintro ⟨hne, h⟩
  rw [← sum_fiberwise univ (G.block (A ∩ Eout) ∘ x) a] at hk
  change ∑ c, fiberCharge (G.block (A ∩ Eout) ∘ x) a c = k at hk
  rw [sum_eq_single_of_mem (G.block (A ∩ Eout) v) (mem_univ _) (fun c _ hc ↦ h c hc.symm)] at hk
  refine ⟨fun hz ↦ hne (hk.trans hz), fun c ↦ ?_⟩
  split
  · subst c
    exact hk
  · exact h c ‹_›

theorem exteriorTarget_mono : Monotone (G.exteriorTarget Eout x a k) := by
  intro A D h v hv
  refine ⟨hv.1, fun d ↦ ?_⟩
  rw [G.fiberCharge_coarsen (inter_subset_inter_right h), sum_filter,
    sum_eq_single_of_mem (G.block (A ∩ Eout) v) (mem_univ _)]
  · rw [hv.2, ite_eq_left rfl]
    rfl
  · intro c _ hc
    simp [hv.2 c, Ne.symm hc]

/-- The event `J` uses the full configuration to connect `B` to the exterior target. -/
def hitsExteriorTarget (B : Set V) (A : Finset E) : Prop :=
  ∃ b ∈ B, ∃ v ∈ G.exteriorTarget Eout x a k A, G.Linked A b v

theorem hitsExteriorTarget_mono (B : Set V) : Monotone (G.hitsExteriorTarget Eout x a k B) := by
  rintro A D h ⟨b, hb, v, hv, hlink⟩
  exact ⟨b, hb, v, G.exteriorTarget_mono Eout x a k h hv, G.linked_mono A h hlink⟩

variable (Ein : Finset E) (boundary : Set V)

/-- The event `X` tests the inner marks on components missing the boundary. -/
def interiorNeutral (A : Finset E) : Prop :=
  ∀ c, (∀ b ∈ boundary, G.block (A ∩ Ein) b ≠ c) → fiberCharge (G.block (A ∩ Ein) ∘ x) a c = 0

theorem interiorNeutral_mono : Monotone (G.interiorNeutral x a Ein boundary) := by
  intro A D h hX d hd
  have h' : A ∩ Ein ⊆ D ∩ Ein := inter_subset_inter_right h
  rw [G.fiberCharge_coarsen h']
  refine sum_eq_zero fun c hc ↦ hX c fun b hb he ↦ hd b hb ?_
  exact (congrArg (G.coarsenCluster h') he).trans (mem_filter.mp hc).2

end StatMech.Network
