module

public import StatMech.Finite.Bonds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Forests in finite multigraphs

A set of edges of a `Network` is a forest when none of its edges has its endpoints linked by the
other ones. This file gives the sum over forests and its deletion–contraction recursion.

Contraction keeps the vertex type and the edge type: it moves the second endpoint of the contracted
edge onto the first, so the second endpoint becomes isolated.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
/-- Adding one bond joins the clusters of its two endpoints and nothing else. -/
theorem linked_insert (A : Finset E) (b : E) (x y : V) :
    G.Linked (insert b A) x y ↔ G.Linked A x y ∨
      (G.Linked A x (G.src b) ∧ G.Linked A (G.dst b) y) ∨
      (G.Linked A x (G.dst b) ∧ G.Linked A (G.src b) y) := by
  constructor
  · intro h
    let s := G.block A (G.src b)
    let t := G.block A (G.dst b)
    let σ : V → G.Cluster A := fun v ↦ if G.block A v = t then s else G.block A v
    have hσ : G.Compatible (insert b A) σ := by
      intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · have hd : σ (G.dst f) = s := ite_eq_left rfl
        rw [hd]
        change (if s = t then s else s) = s
        exact ite_self s
      · have : G.block A (G.src f) = G.block A (G.dst f) := G.edge_linked A hf
        simp only [σ, this]
    have hxy : σ x = σ y := G.eq_of_compatible _ hσ h
    simp only [σ] at hxy
    split_ifs at hxy with hx hy hy
    · exact .inl (hx.trans hy.symm)
    · exact .inr (.inr ⟨hx, hxy⟩)
    · exact .inr (.inl ⟨hxy, hy.symm⟩)
    · exact .inl hxy
  · have he : G.Linked (insert b A) (G.src b) (G.dst b) :=
      G.edge_linked _ (mem_insert_self b A)
    have mono : ∀ {u v}, G.Linked A u v → G.Linked (insert b A) u v :=
      fun h ↦ G.linked_mono A (subset_insert b A) h
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact mono h
    · exact Eq.trans (mono h₁) (Eq.trans he (mono h₂))
    · exact Eq.trans (mono h₁) (Eq.trans (Eq.symm he) (mono h₂))

/-- The vertex map that sends the second endpoint of `e` to the first. -/
def collapse (e : E) : V → V := Function.update id (G.dst e) (G.src e)

/-- Contraction of `e`: all edges are kept and their endpoints are moved by `collapse`. -/
def contract (e : E) : Network V E :=
  ⟨fun b ↦ G.collapse e (G.src b), fun b ↦ G.collapse e (G.dst b)⟩

omit [DecidableEq E] in
@[simp] theorem contract_src (e b : E) : (G.contract e).src b = G.collapse e (G.src b) := rfl

omit [DecidableEq E] in
@[simp] theorem contract_dst (e b : E) : (G.contract e).dst b = G.collapse e (G.dst b) := rfl

omit [DecidableEq E] in
@[simp] theorem collapse_dst (e : E) : G.collapse e (G.dst e) = G.src e :=
  Function.update_self ..

omit [DecidableEq E] in
theorem collapse_of_ne {e : E} {v : V} (h : v ≠ G.dst e) : G.collapse e v = v :=
  Function.update_of_ne h ..

omit [DecidableEq E] in
@[simp] theorem collapse_src (e : E) : G.collapse e (G.src e) = G.src e := by
  by_cases h : G.src e = G.dst e
  · exact (congrArg (G.collapse e) h).trans (G.collapse_dst e)
  · exact G.collapse_of_ne h

/-- A vertex and its image are linked as soon as the contracted bond is open. -/
theorem linked_collapse (e : E) (A : Finset E) (v : V) :
    G.Linked (insert e A) (G.collapse e v) v := by
  by_cases h : v = G.dst e
  · rw [h, collapse_dst]
    exact G.edge_linked _ (mem_insert_self e A)
  · rw [G.collapse_of_ne h]
    rfl

/-- Linking in the contraction is linking in the original graph with the contracted bond open. -/
theorem linked_contract (e : E) (A : Finset E) (x y : V) :
    (G.contract e).Linked A (G.collapse e x) (G.collapse e y) ↔ G.Linked (insert e A) x y := by
  constructor
  · intro h
    have hc : (G.contract e).Compatible A (G.block (insert e A)) := fun f hf ↦
      Eq.trans (G.linked_collapse e A (G.src f)) <|
        Eq.trans (G.edge_linked _ (mem_insert_of_mem hf))
          (Eq.symm (G.linked_collapse e A (G.dst f)))
    have hxy := (G.contract e).eq_of_compatible A hc h
    exact Eq.trans (Eq.symm (G.linked_collapse e A x))
      (Eq.trans hxy (G.linked_collapse e A y))
  · intro h
    refine G.eq_of_compatible (insert e A)
      (σ := fun v ↦ (G.contract e).block A (G.collapse e v)) (fun f hf ↦ ?_) h
    rcases mem_insert.mp hf with rfl | hf
    · simp only [collapse_src, collapse_dst]
    · exact (G.contract e).edge_linked A hf

/-- A set of edges is a forest when no edge of it has its endpoints linked by the other ones.
So loops are never in a forest, and two parallel edges are never both in it. -/
def IsForest (F : Finset E) : Prop := ∀ e ∈ F, ¬ G.Linked (F.erase e) (G.src e) (G.dst e)

omit [DecidableEq V] in
@[simp] theorem isForest_empty : G.IsForest ∅ := by simp [IsForest]

omit [DecidableEq V] in
theorem IsForest.subset {G : Network V E} {F F' : Finset E} (hF : G.IsForest F') (h : F ⊆ F') :
    G.IsForest F :=
  fun e he hl ↦ hF e (h he) (G.linked_mono _ (erase_subset_erase e h) hl)

omit [DecidableEq V] in
theorem IsForest.src_ne_dst {G : Network V E} {F : Finset E} (hF : G.IsForest F) {e : E}
    (he : e ∈ F) : G.src e ≠ G.dst e :=
  fun h ↦ hF e he (congrArg (G.block (F.erase e)) h)

private theorem not_linked_of_isForest_contract {F : Finset E} {e : E}
    (h : G.src e ≠ G.dst e) (hF : (G.contract e).IsForest F) :
    ¬ G.Linked F (G.src e) (G.dst e) := by
  intro hl
  -- Take a smallest part `A` of `F` linking the ends of `e`; any `b ∈ A` closes a cycle in `G / e`.
  obtain ⟨A, hA, hmin⟩ := exists_min_image
    (F.powerset.filter fun A ↦ G.Linked A (G.src e) (G.dst e)) card
    ⟨F, mem_filter.mpr ⟨mem_powerset_self F, hl⟩⟩
  rw [mem_filter, mem_powerset] at hA
  obtain ⟨b, hb⟩ : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact h (G.eq_of_compatible ∅ (σ := id) (by simp [Compatible]) hA.2)
  have hn : ¬ G.Linked (A.erase b) (G.src e) (G.dst e) := fun hb' ↦
    (card_erase_lt_of_mem hb).not_ge <| hmin _ <| mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset b A).trans hA.1), hb'⟩
  refine hF b (hA.1 hb) ((G.linked_contract e _ _ _).mpr ?_)
  refine G.linked_mono _ (insert_subset_insert e (erase_subset_erase b hA.1)) ?_
  have he : G.Linked (insert e (A.erase b)) (G.src e) (G.dst e) :=
    G.edge_linked _ (mem_insert_self _ _)
  have mono : ∀ {u v}, G.Linked (A.erase b) u v → G.Linked (insert e (A.erase b)) u v :=
    fun h ↦ G.linked_mono _ (subset_insert _ _) h
  have hA' := hA.2
  rw [← insert_erase hb, linked_insert] at hA'
  rcases hA' with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact absurd h' hn
  · exact Eq.trans (Eq.symm (mono h₁)) (Eq.trans he (Eq.symm (mono h₂)))
  · exact Eq.trans (mono h₂) (Eq.trans (Eq.symm he) (mono h₁))

/-- For a non-loop edge `e` outside `F`, adding `e` keeps a forest exactly when `F` is a forest of
the contraction. -/
theorem isForest_insert_iff {F : Finset E} {e : E} (he : e ∉ F) (h : G.src e ≠ G.dst e) :
    G.IsForest (insert e F) ↔ (G.contract e).IsForest F := by
  have key : ∀ b ∈ F,
      (G.contract e).Linked (F.erase b) ((G.contract e).src b) ((G.contract e).dst b) ↔
        G.Linked ((insert e F).erase b) (G.src b) (G.dst b) := by
    intro b hb
    rw [erase_insert_of_ne fun hbe : e = b ↦ he (hbe ▸ hb)]
    exact G.linked_contract e _ _ _
  constructor
  · exact fun hF b hb hl ↦ hF b (mem_insert_of_mem hb) ((key b hb).mp hl)
  · intro hF b hb
    rcases mem_insert.mp hb with rfl | hb
    · rw [erase_insert he]
      exact G.not_linked_of_isForest_contract h hF
    · exact fun hl ↦ hF b hb ((key b hb).mpr hl)

omit [DecidableEq V] in
/-- A forest stays a forest after adding an edge exactly when its ends were not yet linked. -/
theorem isForest_insert_iff_not_linked {F : Finset E} {e : E} (he : e ∉ F) :
    G.IsForest (insert e F) ↔ G.IsForest F ∧ ¬ G.Linked F (G.src e) (G.dst e) := by
  constructor
  · refine fun h ↦ ⟨h.subset (subset_insert e F), ?_⟩
    have := h e (mem_insert_self e F)
    rwa [erase_insert he] at this
  rintro ⟨hF, hn⟩ b hb
  rcases mem_insert.mp hb with rfl | hb
  · rwa [erase_insert he]
  rw [erase_insert_of_ne fun h : e = b ↦ he (h ▸ hb), linked_insert]
  -- a path around `b` through `e` would, read backwards, link the ends of `e` through `b`
  have mono : ∀ {u v}, G.Linked (F.erase b) u v → G.Linked F u v :=
    fun h ↦ G.linked_mono _ (erase_subset b F) h
  have hl := G.edge_linked F hb
  rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact hF b hb h
  · exact hn (Eq.trans (Eq.symm (mono h₁)) (Eq.trans hl (Eq.symm (mono h₂))))
  · exact hn (Eq.trans (mono h₂) (Eq.trans (Eq.symm hl) (mono h₁)))

/-- The forests made of edges in `D`. -/
def forests (D : Finset E) : Finset (Finset E) := D.powerset.filter G.IsForest

omit [DecidableEq V] in
@[simp] theorem mem_forests {F D : Finset E} : F ∈ G.forests D ↔ F ⊆ D ∧ G.IsForest F := by
  simp [forests]

omit [DecidableEq V] in
@[simp] theorem forests_empty : G.forests ∅ = {∅} := by
  simp [forests, filter_singleton]

omit [DecidableEq V] in
/-- A loop belongs to no forest. -/
theorem forests_insert_of_loop (D : Finset E) {e : E} (h : G.src e = G.dst e) :
    G.forests (insert e D) = G.forests D := by
  ext F
  simp only [mem_forests]
  exact and_congr_left fun hF ↦ subset_insert_iff_of_notMem fun he ↦ hF.src_ne_dst he h

/-- Deletion and contraction for sums over forests, with any summand. -/
theorem sum_forests_insert {M : Type*} [AddCommMonoid M] (f : Finset E → M) (D : Finset E)
    {e : E} (he : e ∉ D) (h : G.src e ≠ G.dst e) :
    ∑ F ∈ G.forests (insert e D), f F =
      (∑ F ∈ G.forests D, f F) + ∑ F ∈ (G.contract e).forests D, f (insert e F) := by
  unfold forests
  rw [sum_filter, sum_powerset_insert he, sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun F hF ↦ ?_
  have : e ∉ F := fun h' ↦ he (mem_powerset.mp hF h')
  simp only [G.isForest_insert_iff this h]

section ForestSum

variable {R : Type*} [CommSemiring R] (y : E → R)

/-- The forest polynomial of the edges in `D` at the activities `y`. -/
def forestSum (D : Finset E) : R := ∑ F ∈ G.forests D, ∏ e ∈ F, y e

omit [DecidableEq V] in
@[simp] theorem forestSum_empty : G.forestSum y ∅ = 1 := by
  simp [forestSum]

omit [DecidableEq V] in
theorem forestSum_insert_of_loop (D : Finset E) {e : E} (h : G.src e = G.dst e) :
    G.forestSum y (insert e D) = G.forestSum y D := by
  rw [forestSum, G.forests_insert_of_loop D h, forestSum]

/-- Deletion–contraction for the forest polynomial. -/
theorem forestSum_insert (D : Finset E) {e : E} (he : e ∉ D) (h : G.src e ≠ G.dst e) :
    G.forestSum y (insert e D) = G.forestSum y D + y e * (G.contract e).forestSum y D := by
  unfold forestSum
  rw [G.sum_forests_insert _ D he h, mul_sum]
  congr 1
  exact sum_congr rfl fun F hF ↦ prod_insert fun h' ↦ he (((mem_forests _).mp hF).1 h')

end ForestSum

omit [DecidableEq V] in
theorem one_le_forestSum {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {y : E → R} (hy : ∀ e, 0 ≤ y e) (D : Finset E) : 1 ≤ G.forestSum y D := by
  have h := single_le_sum (s := G.forests D) (f := fun F ↦ ∏ e ∈ F, y e)
    (fun F _ ↦ prod_nonneg fun e _ ↦ hy e) (a := ∅) (by simp)
  rwa [prod_empty] at h

omit [DecidableEq E] in
/-- Linking by open bonds is reachability in the simple graph that those bonds span. -/
theorem linked_iff_reachable_fromEdgeSet (A : Finset E) (x y : V) :
    G.Linked A x y ↔
      (SimpleGraph.fromEdgeSet ((fun e ↦ s(G.src e, G.dst e)) '' (A : Set E))).Reachable x y := by
  constructor
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine G.eq_of_compatible A (fun e he ↦ ?_) h
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hl : G.src e = G.dst e
    · rw [hl]
    · exact SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e, he, rfl⟩, hl⟩)
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨⟨e, he, hs⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
      refine Eq.trans ih ?_
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact G.edge_linked A he
      · exact Eq.symm (G.edge_linked A he)

omit [DecidableEq V] in
private theorem deleteEdges_fromEdgeSet_image {F : Finset E} {e : E} (he : e ∈ F)
    (hi : Set.InjOn (fun e ↦ s(G.src e, G.dst e)) F) :
    (SimpleGraph.fromEdgeSet ((fun e ↦ s(G.src e, G.dst e)) '' (F : Set E))).deleteEdges
        {s(G.src e, G.dst e)} =
      SimpleGraph.fromEdgeSet ((fun e ↦ s(G.src e, G.dst e)) '' (F.erase e : Set E)) := by
  ext v w
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Set.mem_image, mem_coe, mem_erase]
  constructor
  · rintro ⟨⟨⟨b, hb, hs⟩, hne⟩, hn⟩
    refine ⟨⟨b, ⟨fun h ↦ hn ?_, hb⟩, hs⟩, hne⟩
    rw [← hs, h]
  · rintro ⟨⟨b, ⟨hbe, hb⟩, hs⟩, hne⟩
    exact ⟨⟨⟨b, hb, hs⟩, hne⟩, fun h ↦ hbe (hi hb he (hs.trans h))⟩

/-- A forest is a set of edges with no loop and no parallel pair whose simple graph is acyclic. -/
theorem isForest_iff_isAcyclic (F : Finset E) :
    G.IsForest F ↔ (∀ e ∈ F, G.src e ≠ G.dst e) ∧
      Set.InjOn (fun e ↦ s(G.src e, G.dst e)) F ∧
      (SimpleGraph.fromEdgeSet ((fun e ↦ s(G.src e, G.dst e)) '' (F : Set E))).IsAcyclic := by
  constructor
  · intro hF
    have hi : Set.InjOn (fun e ↦ s(G.src e, G.dst e)) F := by
      intro a ha b hb hab
      by_contra hne
      have hl := G.edge_linked (F.erase a) (mem_erase.mpr ⟨Ne.symm hne, hb⟩)
      apply hF a ha
      rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
        exact hl
      · rw [h₁, h₂]
        exact Eq.symm hl
    refine ⟨fun e he ↦ hF.src_ne_dst he, hi, ?_⟩
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro v w hvw
    obtain ⟨⟨e, he, hs⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hvw
    rw [← hs, SimpleGraph.isBridge_iff, G.deleteEdges_fromEdgeSet_image he hi,
      ← linked_iff_reachable_fromEdgeSet]
    exact hF e he
  · rintro ⟨hl, hi, ha⟩ e he h
    have hadj : (SimpleGraph.fromEdgeSet
        ((fun e ↦ s(G.src e, G.dst e)) '' (F : Set E))).Adj (G.src e) (G.dst e) :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e, he, rfl⟩, hl e he⟩
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ha hadj
    rw [SimpleGraph.isBridge_iff, G.deleteEdges_fromEdgeSet_image he hi,
      ← linked_iff_reachable_fromEdgeSet] at hb
    exact hb h

end StatMech.Network
