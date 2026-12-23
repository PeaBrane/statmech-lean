module

public import StatMech.Percolation.CutCount.CutTrees

/-!
# Spanning trees that determine a side

Let `K i` be subgraphs of a graph `G`, each with a set `A i` of vertices, such that all edges of
`K i` between `A i` and its complement lie in a fixed finite set `D`. A spanning tree of `K i` and
its edges between `A i` and the complement determine `A i` from its value at one point. So each
spanning tree of `G` occurs for at most `2 ^ |D|` of the sets.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph
namespace StatMech.CutCount.FoldTrees
open CutTrees

variable {V ι : Type*} {G T : SimpleGraph V} {B : Set V}

/-- Along a walk the sides of two sets agree if they agree at the start and the walk changes sides
at the same edges for both. -/
theorem mem_iff_of_walk {A A' : Set V}
    (h : ∀ x y, T.Adj x y → ((x ∈ A ↔ y ∈ A) ↔ (x ∈ A' ↔ y ∈ A'))) :
    ∀ {x y : V} (_ : T.Walk x y), (x ∈ A ↔ x ∈ A') → (y ∈ A ↔ y ∈ A')
  | _, _, .nil, h0 => h0
  | _, _, .cons (v := z) hxz w, h0 => mem_iff_of_walk h w (by
      have := h _ _ hxz
      tauto)

/-- **Counting pairs of a side and a spanning tree.** -/
theorem sum_trees_le (hB : B.Finite) {o : V} (ho : o ∈ B) (I : Finset ι) (K : ι → SimpleGraph V)
    (A : ι → Set V) (D : Finset (Sym2 V)) (hK : ∀ i ∈ I, K i ≤ G)
    (hD : ∀ i ∈ I, ∀ x y, (K i).Adj x y → ¬(x ∈ A i ↔ y ∈ A i) → s(x, y) ∈ D)
    (hoA : ∀ i ∈ I, ∀ j ∈ I, (o ∈ A i ↔ o ∈ A j))
    (hinj : ∀ i ∈ I, ∀ j ∈ I, (∀ x ∈ B, x ∈ A i ↔ x ∈ A j) → i = j) :
    ∑ i ∈ I, (trees (K i) B).ncard ≤ (trees G B).ncard * 2 ^ #D := by
  classical
  have hfin (i : ι) : (trees (K i) B).Finite := finite_trees _ hB
  have hfin' : (trees G B).Finite := finite_trees _ hB
  let σ (i : ι) (T : SimpleGraph V) : Finset (Sym2 V) :=
    {e ∈ D | ∃ x y, T.Adj x y ∧ ¬(x ∈ A i ↔ y ∈ A i) ∧ e = s(x, y)}
  have hσ {i : ι} (hi : i ∈ I) {T : SimpleGraph V} (hT : T ∈ trees (K i) B) {x y : V}
      (hxy : T.Adj x y) : s(x, y) ∈ σ i T ↔ ¬(x ∈ A i ↔ y ∈ A i) := by
    simp only [σ, mem_filter]
    constructor
    · rintro ⟨-, a, b, -, h, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact fun h' ↦ h h'.symm
    · exact fun h ↦ ⟨hD i hi x y (hT.1 hxy) h, x, y, hxy, h, rfl⟩
  have hcard : #(I.sigma fun i ↦ (hfin i).toFinset) ≤ #(hfin'.toFinset ×ˢ D.powerset) := by
    refine card_le_card_of_injOn (fun p ↦ (p.2, σ p.1 p.2)) ?_ ?_
    · rintro ⟨i, T⟩ h
      simp only [mem_coe, mem_sigma, Set.Finite.mem_toFinset] at h
      simp only [mem_coe, mem_product, Set.Finite.mem_toFinset, mem_powerset]
      exact ⟨⟨h.2.1.trans (hK i h.1), h.2.2⟩, filter_subset _ _⟩
    · rintro ⟨i, T⟩ h ⟨j, T'⟩ h' he
      simp only [mem_coe, mem_sigma, Set.Finite.mem_toFinset] at h h'
      obtain ⟨rfl, hs⟩ := Prod.ext_iff.mp he
      simp only at hs
      have hij : i = j := by
        refine hinj i h.1 j h'.1 fun x hx ↦ ?_
        obtain ⟨w⟩ := reachable_of_mem h.2 ho hx
        refine mem_iff_of_walk (fun a b hab ↦ ?_) w (hoA i h.1 j h'.1)
        rw [← not_iff_not, ← hσ h.1 h.2 hab, ← hσ h'.1 h'.2 hab, hs]
      rw [hij]
  rw [card_sigma, card_product, card_powerset] at hcard
  simpa only [← Set.ncard_eq_toFinset_card _ (hfin _), ← Set.ncard_eq_toFinset_card _ hfin']
    using hcard

end StatMech.CutCount.FoldTrees
