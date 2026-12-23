module

public import StatMech.Percolation.CutCount.Defs

/-!
# Spanning trees of vertex sets and their splitting

The spanning trees of the subgraph induced on a vertex set `B` are written as graphs on all
vertices. A spanning tree of `A`, a spanning tree of `D \ A` and an edge `f` between the two sets
join to a spanning tree of `D`. That tree and `f` determine all three. So the number of such pairs,
summed over all `A`, is at most the number of spanning trees of `D` that contain `f`.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
namespace StatMech.CutCount.CutTrees

variable {V : Type*} {G T : SimpleGraph V} {A B D : Set V}

/-- The spanning trees of the subgraph of `G` on `B`, as graphs on all vertices. -/
def trees (G : SimpleGraph V) (B : Set V) : Set (SimpleGraph V) :=
  {T | T ≤ G ∧ (∀ ⦃x y⦄, T.Adj x y → x ∈ B) ∧ (T.induce B).IsTree}

theorem trees_eq_image (G : SimpleGraph V) (B : Set V) :
    trees G B = SimpleGraph.map (Function.Embedding.subtype (· ∈ B)) ''
      {T | T ≤ G.induce B ∧ T.IsTree} := by
  ext T
  constructor
  · rintro ⟨hG, hB, hT⟩
    refine ⟨T.induce B, ⟨fun x y h ↦ hG h, hT⟩, ?_⟩
    ext x y
    simp only [SimpleGraph.map_adj, comap_adj, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, b, h, rfl, rfl⟩
      exact h
    · exact fun h ↦ ⟨⟨x, hB h⟩, ⟨y, hB h.symm⟩, h, rfl, rfl⟩
  · rintro ⟨T, ⟨hG, hT⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x y ⟨-, a, b, h, rfl, rfl⟩
      exact hG h
    · rintro x y ⟨-, a, b, h, rfl, rfl⟩
      exact a.2
    · have h := SimpleGraph.comap_map_eq (Function.Embedding.subtype (· ∈ B)) T
      exact (congrArg IsTree h).mpr hT

theorem ncard_trees (G : SimpleGraph V) (B : Set V) :
    (trees G B).ncard = treeCount (G.induce B) := by
  rw [trees_eq_image, Set.ncard_image_of_injective _ (SimpleGraph.map_injective _)]
  rfl

theorem finite_trees (G : SimpleGraph V) (hB : B.Finite) : (trees G B).Finite := by
  have := hB.to_subtype
  rw [trees_eq_image]
  exact (Set.toFinite _).image _

/-- Edges between points of `B` are the edges of the induced graph. -/
theorem edgeSet_eq_image (hB : ∀ ⦃x y⦄, T.Adj x y → x ∈ B) :
    T.edgeSet = Sym2.map ((↑) : B → V) '' (T.induce B).edgeSet := by
  ext e
  induction e with | _ x y
  constructor
  · intro h
    exact ⟨s(⟨x, hB h⟩, ⟨y, hB (Adj.symm h)⟩), h, rfl⟩
  · rintro ⟨e, he, h⟩
    rw [← h]
    induction e with | _ a b
    exact he

theorem ncard_edgeSet_eq (hB : ∀ ⦃x y⦄, T.Adj x y → x ∈ B) :
    T.edgeSet.ncard = (T.induce B).edgeSet.ncard := by
  rw [edgeSet_eq_image hB, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]

theorem finite_edgeSet (hf : B.Finite) (hB : ∀ ⦃x y⦄, T.Adj x y → x ∈ B) : T.edgeSet.Finite := by
  have := hf.to_subtype
  rw [edgeSet_eq_image hB]
  exact (Set.toFinite _).image _

theorem ncard_edgeSet_add_one (hf : B.Finite) (hT : T ∈ trees G B) :
    T.edgeSet.ncard + 1 = B.ncard := by
  have := hf.to_subtype
  rw [ncard_edgeSet_eq hT.2.1, hT.2.2.ncard_edgeSet_add_one, Nat.card_coe_set_eq]

/-- Two trees and an edge between them form a tree. -/
theorem join_mem (hA : A.Finite) (hB : B.Finite) (hAB : Disjoint A B) {S T : SimpleGraph V}
    (hS : S ∈ trees G A) (hT : T ∈ trees G B) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : G.Adj x y) : S ⊔ T ⊔ fromEdgeSet {s(x, y)} ∈ trees G (A ∪ B) := by
  set R := S ⊔ T ⊔ fromEdgeSet {s(x, y)} with hR
  have hSR : S ≤ R := le_sup_left.trans le_sup_left
  have hTR : T ≤ R := le_sup_right.trans le_sup_left
  have hadj : R.Adj x y := Or.inr (by simp [hxy.ne])
  have hmem : ∀ ⦃u v⦄, R.Adj u v → u ∈ A ∪ B := by
    rintro u v ((h | h) | h)
    · exact Or.inl (hS.2.1 h)
    · exact Or.inr (hT.2.1 h)
    · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
      obtain ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩ := h
      · exact Or.inl hx
      · exact Or.inr hy
  refine ⟨sup_le (sup_le hS.1 hT.1) ?_, hmem, ?_⟩
  · intro u v h
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := h
    · exact hxy
    · exact hxy.symm
  have := (hA.union hB).to_subtype
  rw [isTree_iff_connected_and_card]
  constructor
  · exact connected_induce_union
      (hS.2.2.connected.preconnected.mono fun a b h ↦ hSR h)
      (hT.2.2.connected.preconnected.mono fun a b h ↦ hTR h) hx hy hadj
  have hn : x ∉ B := Set.disjoint_left.mp hAB hx
  have hm : y ∉ A := Set.disjoint_right.mp hAB hy
  have he : R.edgeSet = S.edgeSet ∪ T.edgeSet ∪ {s(x, y)} := by
    rw [hR, edgeSet_sup, edgeSet_sup, edgeSet_fromEdgeSet]
    congr 1
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    simpa using hxy.ne
  have hd : Disjoint S.edgeSet T.edgeSet := by
    rw [Set.disjoint_left]
    intro e
    induction e with | _ a b
    exact fun h h' ↦ Set.disjoint_left.mp hAB (hS.2.1 h) (hT.2.1 h')
  have hd' : Disjoint (S.edgeSet ∪ T.edgeSet) {s(x, y)} := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h)
    · exact hm (hS.2.1 (Adj.symm h))
    · exact hn (hT.2.1 h)
  have hSf := finite_edgeSet hA hS.2.1
  have hTf := finite_edgeSet hB hT.2.1
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← ncard_edgeSet_eq hmem, he,
    Set.ncard_union_eq hd' (hSf.union hTf), Set.ncard_union_eq hd hSf hTf, Set.ncard_singleton,
    Set.ncard_union_eq hAB hA hB, ← ncard_edgeSet_add_one hA hS, ← ncard_edgeSet_add_one hB hT]
  omega

theorem reachable_of_mem (hT : T ∈ trees G B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    T.Reachable x y :=
  (hT.2.2.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (Embedding.induce B).toHom

/-- The tree and the edge determine the two sides and the two trees. -/
theorem join_inj {p : V} {f : Sym2 V} {A A' : Set V} (hA : A ⊆ D) (hA' : A' ⊆ D) (hp : p ∈ D)
    (hpA : p ∉ A) (hpA' : p ∉ A') {S T S' T' : SimpleGraph V}
    (hf : ∃ x ∈ A, ∃ y ∉ A, f = s(x, y)) (hf' : ∃ x ∈ A', ∃ y ∉ A', f = s(x, y))
    (hS : S ∈ trees G A) (hT : T ∈ trees G (D \ A))
    (hS' : S' ∈ trees G A') (hT' : T' ∈ trees G (D \ A'))
    (h : S ⊔ T ⊔ fromEdgeSet {f} = S' ⊔ T' ⊔ fromEdgeSet {f}) : A = A' ∧ S = S' ∧ T = T' := by
  have key {A : Set V} {S T : SimpleGraph V} (hA : A ⊆ D) (hpA : p ∉ A)
      (hf : ∃ x ∈ A, ∃ y ∉ A, f = s(x, y))
      (hS : S ∈ trees G A) (hT : T ∈ trees G (D \ A)) :
      S ⊔ T = (S ⊔ T ⊔ fromEdgeSet {f}) \ fromEdgeSet {f} ∧
        A = {z ∈ D | ¬(S ⊔ T).Reachable p z} := by
    constructor
    · rw [sup_sdiff_right_self]
      refine (Disjoint.sdiff_eq_left ?_).symm
      rw [← disjoint_edgeSet, Set.disjoint_left]
      intro e he he'
      obtain ⟨x, hx, y, hy, rfl⟩ := hf
      obtain rfl : e = s(x, y) := by simpa using (edgeSet_fromEdgeSet _ ▸ he').1
      rcases he with he | he
      · exact hy (hS.2.1 (Adj.symm he))
      · exact (hT.2.1 he).2 hx
    · ext z
      constructor
      · intro hz
        refine ⟨hA hz, ?_⟩
        rintro ⟨w⟩
        have hw : ∀ {a b : V} (w : (S ⊔ T).Walk a b), a ∉ A → b ∉ A := by
          intro a b w
          induction w with
          | nil => exact id
          | cons h w ih =>
            refine fun ha ↦ ih ?_
            rcases h with h | h
            · exact absurd (hS.2.1 h) ha
            · exact (hT.2.1 h.symm).2
        exact hw w hpA hz
      · rintro ⟨hz, h⟩
        by_contra hzA
        exact h ((reachable_of_mem hT ⟨hp, hpA⟩ ⟨hz, hzA⟩).mono le_sup_right)
  obtain ⟨h1, h2⟩ := key hA hpA hf hS hT
  obtain ⟨h1', h2'⟩ := key hA' hpA' hf' hS' hT'
  have he : S ⊔ T = S' ⊔ T' := by rw [h1, h1', h]
  obtain rfl : A = A' := by rw [h2, h2', he]
  refine ⟨rfl, ?_, ?_⟩
  · have hr {S T : SimpleGraph V} (hS : S ∈ trees G A) (hT : T ∈ trees G (D \ A)) (x y : V) :
        S.Adj x y ↔ (S ⊔ T).Adj x y ∧ x ∈ A :=
      ⟨fun h ↦ ⟨Or.inl h, hS.2.1 h⟩, fun h ↦ h.1.resolve_right fun h' ↦ (hT.2.1 h').2 h.2⟩
    ext x y
    rw [hr hS hT, hr hS' hT', he]
  · have hr {S T : SimpleGraph V} (hS : S ∈ trees G A) (hT : T ∈ trees G (D \ A)) (x y : V) :
        T.Adj x y ↔ (S ⊔ T).Adj x y ∧ x ∉ A :=
      ⟨fun h ↦ ⟨Or.inr h, (hT.2.1 h).2⟩, fun h ↦ h.1.resolve_left fun h' ↦ h.2 (hS.2.1 h')⟩
    ext x y
    rw [hr hS hT, hr hS' hT', he]

/-- **Splitting a tree at an edge.** Sum over sets `A ⊆ D` that miss a point `p` of `D` and have the
edge `f` on their boundary: the pairs of spanning trees of `A` and `D \ A` are at most as many as
the spanning trees of `D` through `f`. -/
theorem sum_split_le (hD : D.Finite) {p : V} (hp : p ∈ D) {f : Sym2 V} (𝒜 : Finset (Set V))
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ D ∧ p ∉ A ∧ ∃ x ∈ A, ∃ y ∈ D \ A, G.Adj x y ∧ f = s(x, y)) :
    ∑ A ∈ 𝒜, (trees G A).ncard * (trees G (D \ A)).ncard ≤
      {T ∈ trees G D | f ∈ T.edgeSet}.ncard := by
  classical
  have hs (A : Set V) : ∃ s : Finset (SimpleGraph V), A ⊆ D → (s : Set _) = trees G A := by
    by_cases h : A ⊆ D
    · exact ⟨(finite_trees G (hD.subset h)).toFinset, fun _ ↦ by simp⟩
    · exact ⟨∅, fun h' ↦ absurd h' h⟩
  choose s hs using hs
  have hcard {A : Set V} (hA : A ⊆ D) : (trees G A).ncard = #(s A) := by
    rw [← hs A hA, Set.ncard_coe_finset]
  have hmem {A : Set V} (hA : A ⊆ D) {T : SimpleGraph V} : T ∈ s A ↔ T ∈ trees G A := by
    rw [← hs A hA, mem_coe]
  have hfin : {T ∈ trees G D | f ∈ T.edgeSet}.Finite := (finite_trees G hD).subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc ∑ A ∈ 𝒜, (trees G A).ncard * (trees G (D \ A)).ncard
      = #(𝒜.sigma fun A ↦ s A ×ˢ s (D \ A)) := by
        rw [card_sigma]
        refine sum_congr rfl fun A hA ↦ ?_
        rw [card_product, hcard (h𝒜 A hA).1, hcard Set.sdiff_subset]
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun a ↦ a.2.1 ⊔ a.2.2 ⊔ fromEdgeSet {f}) ?_ ?_
        · rintro ⟨A, S, T⟩ h
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product] at h
          obtain ⟨hA, hS, hT⟩ := h
          obtain ⟨hAD, hpA, x, hx, y, hy, hxy, rfl⟩ := h𝒜 A hA
          rw [hmem hAD] at hS
          rw [hmem Set.sdiff_subset] at hT
          have hj := join_mem (hD.subset hAD) (hD.subset Set.sdiff_subset) Set.disjoint_sdiff_right
            hS hT hx hy hxy
          rw [Set.union_sdiff_cancel hAD] at hj
          simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
          refine ⟨hj, Or.inr ?_⟩
          simp [hxy.ne]
        · rintro ⟨A, S, T⟩ h ⟨A', S', T'⟩ h' he
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product] at h h'
          obtain ⟨hA, hS, hT⟩ := h
          obtain ⟨hA', hS', hT'⟩ := h'
          obtain ⟨hAD, hpA, x, hx, y, hy, -, hf⟩ := h𝒜 A hA
          obtain ⟨hAD', hpA', x', hx', y', hy', -, hf'⟩ := h𝒜 A' hA'
          rw [hmem hAD] at hS
          rw [hmem Set.sdiff_subset] at hT
          rw [hmem hAD'] at hS'
          rw [hmem Set.sdiff_subset] at hT'
          obtain ⟨rfl, rfl, rfl⟩ := join_inj hAD hAD' hp hpA hpA' ⟨x, hx, y, hy.2, hf⟩
            ⟨x', hx', y', hy'.2, hf'⟩ hS hT hS' hT' he
          rfl

/-- A tree has at most as many edges in `B` as `B` has points. -/
theorem card_filter_edges_le (hB : B.Finite) (hBD : B ⊆ D) (hT : T ∈ trees G D)
    {E : Finset (Sym2 V)} (hE : ∀ f ∈ E, ∀ v ∈ f, v ∈ B) [DecidablePred (· ∈ T.edgeSet)] :
    #{f ∈ E | f ∈ T.edgeSet} ≤ B.ncard := by
  have := hB.to_subtype
  rcases isEmpty_or_nonempty B with h | h
  · rw [card_eq_zero.mpr]
    · exact Nat.zero_le _
    refine filter_eq_empty_iff.mpr fun f hf _ ↦ ?_
    induction f with | _ x y
    exact h.false ⟨x, hE _ hf x (by simp)⟩
  have ha : (T.induce B).IsAcyclic := by
    refine IsAcyclic.comap (G' := T.induce D) ⟨fun x ↦ ⟨x, hBD x.2⟩, fun h ↦ h⟩ ?_
      hT.2.2.isAcyclic
    exact fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  have hc := ha.ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq] at hc
  have hs : ((E.filter (· ∈ T.edgeSet) : Finset _) : Set (Sym2 V)) ⊆
      Sym2.map ((↑) : B → V) '' (T.induce B).edgeSet := by
    intro f hf
    obtain ⟨hf, hT⟩ := mem_filter.mp hf
    induction f with | _ x y
    exact ⟨s(⟨x, hE _ hf x (by simp)⟩, ⟨y, hE _ hf y (by simp)⟩), hT, rfl⟩
  have h1 := Set.ncard_le_ncard hs ((Set.toFinite _).image _)
  rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)] at h1
  omega

/-- Counting pairs of a spanning tree of `D` and one of its edges in `B ⊆ D`. -/
theorem sum_through_le (hD : D.Finite) (hBD : B ⊆ D) {E : Finset (Sym2 V)}
    (hE : ∀ f ∈ E, ∀ v ∈ f, v ∈ B) :
    ∑ f ∈ E, {T ∈ trees G D | f ∈ T.edgeSet}.ncard ≤ (trees G D).ncard * B.ncard := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (SimpleGraph V), (s : Set _) = trees G D :=
    ⟨(finite_trees G hD).toFinset, by simp⟩
  have h1 (f : Sym2 V) : {T ∈ trees G D | f ∈ T.edgeSet}.ncard = #{T ∈ s | f ∈ T.edgeSet} := by
    rw [← Set.ncard_coe_finset, coe_filter, ← hs]
    rfl
  simp_rw [h1, card_filter]
  rw [sum_comm, ← hs, Set.ncard_coe_finset, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT ↦ ?_
  rw [← card_filter]
  exact card_filter_edges_le (hD.subset hBD) hBD (hs ▸ mem_coe.mpr hT) hE

end StatMech.CutCount.CutTrees
