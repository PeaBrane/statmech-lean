module

public import StatMech.Potts.Association
public import StatMech.Finite.Forest.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Clusters as finite sets of vertices

The clusters of a configuration form a partition of the vertices. One more open edge replaces two
of them by their union. If the vertices of some clusters are removed, the other clusters do not
change.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-- The sets in `C` are the cells of a partition, and `c x` is the cell of `x`. -/
structure IsCells {V : Type*} (C : Finset (Finset V)) (c : V → Finset V) : Prop where
  mem : ∀ x, c x ∈ C
  self : ∀ x, x ∈ c x
  uniq : ∀ K ∈ C, ∀ x ∈ K, c x = K
  nonempty : ∀ K ∈ C, K.Nonempty

namespace IsCells
variable {V : Type*} {C : Finset (Finset V)} {c : V → Finset V} (h : IsCells C c)
include h

theorem disjoint {K L : Finset V} (hK : K ∈ C) (hL : L ∈ C) (hne : K ≠ L) : Disjoint K L :=
  Finset.disjoint_left.mpr fun x hx hy ↦ hne ((h.uniq K hK x hx).symm.trans (h.uniq L hL x hy))

theorem sum_eq [Fintype V] (f : V → Finset V → ℝ) :
    ∑ x, f x (c x) = ∑ K ∈ C, ∑ x ∈ K, f x K := by
  have hu : (univ : Finset V) = C.biUnion (fun K ↦ K) := by
    ext x
    simpa using ⟨c x, h.mem x, h.self x⟩
  rw [hu, sum_biUnion fun K hK L hL hne ↦ h.disjoint hK hL hne]
  exact sum_congr rfl fun K hK ↦ sum_congr rfl fun x hx ↦ by rw [h.uniq K hK x hx]

end IsCells

/-- Two cells are replaced by their union. -/
def merge {V : Type*} (C : Finset (Finset V)) (K L : Finset V) : Finset (Finset V) :=
  insert (K ∪ L) ((C.erase K).erase L)

/-- A merge does not change the partition if the two cells are the same. -/
theorem merge_self {V : Type*} {C : Finset (Finset V)} {K : Finset V} (hK : K ∈ C) :
    merge C K K = C := by
  rw [merge, union_self, erase_eq_of_notMem (notMem_erase K C), insert_erase hK]

theorem prod_merge {V : Type*} {C : Finset (Finset V)} {c : V → Finset V} (h : IsCells C c)
    {K L : Finset V} (hK : K ∈ C) (g : Finset V → ℝ) :
    ∏ M ∈ merge C K L, g M = g (K ∪ L) * ∏ M ∈ (C.erase K).erase L, g M := by
  refine prod_insert fun hm ↦ ?_
  obtain ⟨x, hx⟩ := h.nonempty K hK
  have hm' := (mem_erase.mp (mem_erase.mp hm).2)
  exact hm'.1 ((h.uniq _ hm'.2 x (mem_union_left _ hx)).symm.trans (h.uniq K hK x hx))

theorem prod_cells {V : Type*} {C : Finset (Finset V)} {K L : Finset V} (hK : K ∈ C) (hL : L ∈ C)
    (hne : K ≠ L) (g : Finset V → ℝ) :
    ∏ M ∈ C, g M = g K * (g L * ∏ M ∈ (C.erase K).erase L, g M) := by
  rw [mul_prod_erase _ g (mem_erase.mpr ⟨hne.symm, hL⟩), mul_prod_erase _ g hK]

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- The cluster of `x`, as a set of vertices. -/
def cluster (A : Finset E) (x : V) : Finset V := univ.filter (G.Linked A x)

/-- All clusters, isolated vertices included. -/
def clusters (A : Finset E) : Finset (Finset V) := univ.image (G.cluster A)

variable {G} {A : Finset E}

@[simp] theorem mem_cluster {x y : V} : y ∈ G.cluster A x ↔ G.Linked A x y := by
  simp [cluster]

theorem cluster_eq {x y : V} (h : G.Linked A x y) : G.cluster A x = G.cluster A y := by
  ext z
  rw [mem_cluster, mem_cluster]
  exact ⟨fun hz ↦ Eq.trans (Eq.symm h) hz, fun hz ↦ Eq.trans h hz⟩

variable (G A) in
theorem isCells : IsCells (G.clusters A) (G.cluster A) where
  mem x := mem_image_of_mem _ (mem_univ x)
  self x := mem_cluster.mpr rfl
  uniq K hK x hx := by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hK
    exact (cluster_eq (mem_cluster.mp hx)).symm
  nonempty K hK := by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hK
    exact ⟨y, mem_cluster.mpr rfl⟩

variable (G A) in
theorem card_clusters : #(G.clusters A) = G.count A := by
  let f : G.Cluster A → Finset V :=
    Quotient.lift (G.cluster A) fun _ _ h ↦ cluster_eq (Quotient.sound h)
  have hf : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y h ↦ ?_
    have h' : G.cluster A x = G.cluster A y := h
    exact mem_cluster.mp (h' ▸ mem_cluster.mpr rfl : y ∈ G.cluster A x)
  have : G.clusters A = univ.image f := by
    ext K
    constructor
    · intro hK
      obtain ⟨y, -, rfl⟩ := mem_image.mp hK
      exact mem_image.mpr ⟨G.block A y, mem_univ _, rfl⟩
    · intro hK
      obtain ⟨a, -, rfl⟩ := mem_image.mp hK
      refine Quotient.inductionOn a fun y ↦ ?_
      exact mem_image_of_mem _ (mem_univ y)
  rw [this, card_image_of_injective _ hf, card_univ]
  rfl

theorem cluster_insert (e : E) (x : V) :
    G.cluster (insert e A) x =
      if x ∈ G.cluster A (G.src e) ∪ G.cluster A (G.dst e) then
        G.cluster A (G.src e) ∪ G.cluster A (G.dst e) else G.cluster A x := by
  have symm : ∀ {u v}, G.Linked A u v → G.Linked A v u := fun h ↦ Eq.symm h
  have trans : ∀ {u v w}, G.Linked A u v → G.Linked A v w → G.Linked A u w :=
    fun h h' ↦ Eq.trans h h'
  ext y
  rw [mem_cluster, linked_insert]
  split_ifs with h
  · simp only [mem_union, mem_cluster] at h ⊢
    constructor
    · rintro (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact h.imp (trans · h') (trans · h')
      · exact .inr h₂
      · exact .inl h₂
    · rintro (h' | h') <;> rcases h with h | h
      · exact .inl (trans (symm h) h')
      · exact .inr (.inr ⟨symm h, h'⟩)
      · exact .inr (.inl ⟨symm h, h'⟩)
      · exact .inl (trans (symm h) h')
  · simp only [mem_union, mem_cluster, not_or] at h ⊢
    exact ⟨fun h' ↦ h'.elim id fun h' ↦ h'.elim (fun h' ↦ absurd (symm h'.1) h.1)
      fun h' ↦ absurd (symm h'.1) h.2, .inl⟩

theorem clusters_insert (e : E) :
    G.clusters (insert e A) =
      merge (G.clusters A) (G.cluster A (G.src e)) (G.cluster A (G.dst e)) := by
  have hc := G.isCells A
  ext K
  constructor
  · intro hK
    obtain ⟨x, -, rfl⟩ := mem_image.mp hK
    rw [cluster_insert]
    split_ifs with h
    · exact mem_insert_self _ _
    · rw [mem_union, not_or] at h
      refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hc.mem x⟩⟩)
      · exact fun h' ↦ h.2 (h' ▸ hc.self x)
      · exact fun h' ↦ h.1 (h' ▸ hc.self x)
  · intro hK
    rcases mem_insert.mp hK with rfl | hK
    · refine mem_image.mpr ⟨G.src e, mem_univ _, ?_⟩
      rw [cluster_insert, ite_eq_left (mem_union_left _ (hc.self _))]
    · obtain ⟨h₂, hK⟩ := mem_erase.mp hK
      obtain ⟨h₁, hK⟩ := mem_erase.mp hK
      obtain ⟨x, -, rfl⟩ := mem_image.mp hK
      refine mem_image.mpr ⟨x, mem_univ _, ?_⟩
      rw [cluster_insert, ite_eq_right]
      rw [mem_union, not_or]
      exact ⟨fun h ↦ h₁ (hc.uniq _ (hc.mem _) x h), fun h ↦ h₂ (hc.uniq _ (hc.mem _) x h)⟩

/-- A product over clusters increases with the configuration if its factors do under unions. -/
theorem prod_clusters_mono {g : Finset V → ℝ} (h₀ : ∀ K, 0 ≤ g K)
    (hg : ∀ K L, Disjoint K L → g K * g L ≤ g (K ∪ L)) {A B : Finset E} (hAB : A ⊆ B) :
    ∏ K ∈ G.clusters A, g K ≤ ∏ K ∈ G.clusters B, g K := by
  rw [← sdiff_union_of_subset hAB]
  generalize B \ A = D
  induction D using Finset.induction_on with
  | empty => rw [empty_union]
  | insert e D _ ih =>
    refine ih.trans ?_
    rw [insert_union, clusters_insert]
    have hc := G.isCells (D ∪ A)
    by_cases hne : G.cluster (D ∪ A) (G.src e) = G.cluster (D ∪ A) (G.dst e)
    · rw [← hne, merge_self (hc.mem _)]
    · rw [prod_merge hc (hc.mem _), prod_cells (hc.mem _) (hc.mem _) hne, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg _ _ (hc.disjoint (hc.mem _) (hc.mem _) hne))
        (prod_nonneg fun K _ ↦ h₀ K)

theorem prod_clusters_anti {g : Finset V → ℝ} (h₀ : ∀ K, 0 ≤ g K)
    (hg : ∀ K L, Disjoint K L → g (K ∪ L) ≤ g K * g L) {A B : Finset E} (hAB : A ⊆ B) :
    ∏ K ∈ G.clusters B, g K ≤ ∏ K ∈ G.clusters A, g K := by
  rw [← sdiff_union_of_subset hAB]
  generalize B \ A = D
  induction D using Finset.induction_on with
  | empty => rw [empty_union]
  | insert e D _ ih =>
    refine le_trans ?_ ih
    rw [insert_union, clusters_insert]
    have hc := G.isCells (D ∪ A)
    by_cases hne : G.cluster (D ∪ A) (G.src e) = G.cluster (D ∪ A) (G.dst e)
    · rw [← hne, merge_self (hc.mem _)]
    · rw [prod_merge hc (hc.mem _), prod_cells (hc.mem _) (hc.mem _) hne, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg _ _ (hc.disjoint (hc.mem _) (hc.mem _) hne))
        (prod_nonneg fun K _ ↦ h₀ K)

/-- The edges of `A` with both ends in `W`. -/
def inner (G : Network V E) (W : Finset V) (A : Finset E) : Finset E :=
  A.filter fun e ↦ G.src e ∈ W ∧ G.dst e ∈ W

/-- No edge of `A` leaves `W`. -/
def Closed (G : Network V E) (W : Finset V) (A : Finset E) : Prop :=
  ∀ e ∈ A, G.src e ∈ W ↔ G.dst e ∈ W

omit [Fintype V] in
theorem inner_subset (W : Finset V) : G.inner W A ⊆ A := filter_subset _ _

theorem cluster_inner {W : Finset V} (hW : G.Closed W A) {x : V} (hx : x ∈ W) :
    G.cluster (G.inner W A) x = G.cluster A x := by
  ext y
  rw [mem_cluster, mem_cluster]
  refine ⟨G.linked_mono _ (inner_subset W), fun h ↦ ?_⟩
  let σ : V → Option (G.Cluster (G.inner W A)) := fun v ↦
    if v ∈ W then some (G.block _ v) else none
  have hσ : G.Compatible A σ := by
    intro e he
    by_cases hs : G.src e ∈ W
    · have hd := (hW e he).mp hs
      simp only [σ, ite_eq_left hs, ite_eq_left hd, Option.some.injEq]
      exact G.edge_linked _ (mem_filter.mpr ⟨he, hs, hd⟩)
    · simp only [σ, ite_eq_right hs, ite_eq_right (mt (hW e he).mpr hs)]
  have hxy : σ x = σ y := G.eq_of_compatible A hσ h
  simp only [σ, ite_eq_left hx] at hxy
  split_ifs at hxy
  exact Option.some.inj hxy

theorem cluster_inner_of_notMem {W : Finset V} {x : V} (hx : x ∉ W) :
    G.cluster (G.inner W A) x = {x} := by
  ext y
  rw [mem_cluster, mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  let σ : V → Option V := fun v ↦ if v ∈ W then none else some v
  have hσ : G.Compatible (G.inner W A) σ := by
    intro e he
    have he' := (mem_filter.mp he).2
    simp only [σ, ite_eq_left he'.1, ite_eq_left he'.2]
  have hxy : σ x = σ y := G.eq_of_compatible _ hσ h
  simp only [σ, ite_eq_right hx] at hxy
  split_ifs at hxy
  exact (Option.some.inj hxy).symm

theorem cluster_subset {W : Finset V} (hW : G.Closed W A) {x : V} (hx : x ∈ W) :
    G.cluster A x ⊆ W := by
  intro y hy
  have := G.eq_of_compatible A (σ := fun v ↦ v ∈ W) (fun e he ↦ propext (hW e he))
    (mem_cluster.mp hy)
  exact this.mp hx

variable {U : Finset (Finset V)}

theorem closed_of_subset (hU : U ⊆ G.clusters A) : G.Closed (U.biUnion id)ᶜ A := by
  have key : ∀ x, x ∈ U.biUnion id ↔ G.cluster A x ∈ U := by
    intro x
    constructor
    · intro h
      obtain ⟨K, hK, hx⟩ := mem_biUnion.mp h
      rwa [(G.isCells A).uniq K (hU hK) x hx]
    · exact fun h ↦ mem_biUnion.mpr ⟨_, h, (G.isCells A).self x⟩
  intro e he
  rw [mem_compl, mem_compl, key, key, cluster_eq (G.edge_linked A he)]

/-- Remove the vertices of the clusters in `U`. What is left of the partition is unchanged, and
the removed vertices become isolated. -/
theorem prod_inner (hU : U ⊆ G.clusters A) (g : Finset V → ℝ) :
    ∏ K ∈ G.clusters (G.inner (U.biUnion id)ᶜ A), g (K ∩ (U.biUnion id)ᶜ) =
      g ∅ ^ #(U.biUnion id) * ∏ K ∈ G.clusters A \ U, g K := by
  set W := (U.biUnion id)ᶜ with hWdef
  have hW : G.Closed W A := closed_of_subset hU
  have hc := G.isCells A
  have hsub : ∀ K ∈ G.clusters A \ U, K ⊆ W := by
    intro K hK x hx
    obtain ⟨hK, hKU⟩ := mem_sdiff.mp hK
    refine mem_compl.mpr fun h ↦ hKU ?_
    obtain ⟨L, hL, hxL⟩ := mem_biUnion.mp h
    rwa [← hc.uniq K hK x hx, hc.uniq L (hU hL) x hxL]
  have hset : G.clusters (G.inner W A) =
      (U.biUnion id).image (fun x ↦ ({x} : Finset V)) ∪ (G.clusters A \ U) := by
    ext K
    constructor
    · intro hK
      obtain ⟨x, -, rfl⟩ := mem_image.mp hK
      by_cases hx : x ∈ W
      · rw [cluster_inner hW hx]
        refine mem_union_right _ (mem_sdiff.mpr ⟨hc.mem x, fun h ↦ ?_⟩)
        exact mem_compl.mp hx (mem_biUnion.mpr ⟨_, h, hc.self x⟩)
      · rw [cluster_inner_of_notMem hx]
        exact mem_union_left _ (mem_image_of_mem _ (by simpa [hWdef] using hx))
    · intro hK
      rcases mem_union.mp hK with hK | hK
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
        rw [← cluster_inner_of_notMem (G := G) (A := A) (W := W) (by simpa [hWdef] using hx)]
        exact (G.isCells _).mem x
      · obtain ⟨x, hx⟩ := hc.nonempty K (mem_sdiff.mp hK).1
        rw [← hc.uniq K (mem_sdiff.mp hK).1 x hx, ← cluster_inner hW (hsub K hK hx)]
        exact (G.isCells _).mem x
  have hdis : Disjoint ((U.biUnion id).image (fun x ↦ ({x} : Finset V))) (G.clusters A \ U) := by
    refine Finset.disjoint_left.mpr fun K hK hK' ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hK
    exact mem_compl.mp (hsub _ hK' (mem_singleton_self x)) hx
  rw [hset, prod_union hdis, prod_image fun x _ y _ h ↦ singleton_injective h]
  congr 1
  · rw [prod_congr rfl fun x hx ↦ ?_, prod_const]
    rw [singleton_inter_of_notMem (by simpa [hWdef] using hx)]
  · exact prod_congr rfl fun K hK ↦ by rw [inter_eq_left.mpr (hsub K hK)]

end StatMech.Network
