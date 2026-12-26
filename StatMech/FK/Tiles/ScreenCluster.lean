module

public import StatMech.FK.Tiles.Screening

/-!
# Splitting at the clusters of the inner bonds

Deleting open edges outside the selected clusters preserves every path from a seed.
At the all-open corner the screening event only tests the bonds between the two blocks.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Occupation

variable {E V : Type} {G : Network V E} {A B I O : Finset E}

theorem picked_subset (G : Network V E) (I A : Finset E) : picked G I A ⊆ A :=
  filter_subset _ _

/-- Any thinning that keeps the selected edges preserves the selection. -/
theorem picked_stable (keep : picked G I A ⊆ B) (sub : B ⊆ A) :
    picked G I B = picked G I A := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨he, i, hi, h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨sub he, i, hi, G.linked_mono B sub h⟩
  intro e he
  refine mem_filter.mpr ⟨keep he, ?_⟩
  obtain ⟨i, hi, h⟩ := (mem_filter.mp he).2
  -- Reachability from the seed in B is constant along every edge of A.
  have hc : G.Compatible A (G.Linked B (G.src i)) := by
    intro f hf
    apply propext
    constructor
    · intro hs
      have hp : f ∈ picked G I A := mem_filter.mpr ⟨hf, i, hi, G.linked_mono B sub hs⟩
      exact hs.trans (G.edge_linked B (keep hp))
    · intro hd
      have hs := (G.linked_mono B sub hd).trans (G.edge_linked A hf).symm
      have hp : f ∈ picked G I A := mem_filter.mpr ⟨hf, i, hi, hs⟩
      exact hd.trans (G.edge_linked B (keep hp)).symm
  exact ⟨i, hi, (G.eq_of_compatible A hc h).mp rfl⟩

/-- No unselected open edge has an endpoint in the selected clusters. -/
theorem picked_cut [DecidableEq E] {X : Finset E} (hX : X ⊆ A \ picked G I A) :
    Cut G (picked G I A) X := by
  refine ⟨{x | ∃ i ∈ I, G.Linked A (G.src i) x}, ?_, ?_⟩
  · intro e he
    obtain ⟨he, i, hi, h⟩ := mem_filter.mp he
    exact ⟨⟨i, hi, h⟩, ⟨i, hi, h.trans (G.edge_linked A he)⟩⟩
  intro e he
  obtain ⟨ha, hp⟩ := mem_sdiff.mp (hX he)
  refine ⟨fun h ↦ hp (mem_filter.mpr ⟨ha, h⟩), ?_⟩
  rintro ⟨i, hi, h⟩
  exact hp (mem_filter.mpr ⟨ha, i, hi, h.trans (G.edge_linked A ha).symm⟩)

/-- Both endpoints of every edge in a tested block, including shared vertices. -/
def bondEnds (G : Network V E) (I : Finset E) : Set V :=
  {x | ∃ i ∈ I, x = G.src i ∨ x = G.dst i}

private theorem linked_bondEnd {x : V} (hI : I ⊆ A) (hx : x ∈ bondEnds G I) :
    ∃ i ∈ I, G.Linked A (G.src i) x := by
  obtain ⟨i, hi, rfl | rfl⟩ := hx
  · exact ⟨i, hi, rfl⟩
  · exact ⟨i, hi, G.edge_linked A (hI hi)⟩

variable [Fintype E] [DecidableEq E]

private theorem upper_subsets (hA : A ∈ cell I O univ univ) : I ⊆ A ∧ O ⊆ A := by
  simpa only [univ_inter, inter_eq_right] using (mem_filter.mp hA).2

/-- A path between the two open blocks exists exactly when the middle edges alone
connect some pair of their endpoints. A shared vertex counts as a path of length zero. -/
theorem screened_iff_middle (hA : A ∈ cell I O univ univ) :
    screened G I O A ↔
      ∀ x ∈ bondEnds G I, ∀ y ∈ bondEnds G O, ¬ G.Linked (A \ (I ∪ O)) x y := by
  constructor
  · intro hs x hx y hy hxy
    obtain ⟨hi, ho⟩ := upper_subsets hA
    obtain ⟨i, hi, hix⟩ := linked_bondEnd hi hx
    obtain ⟨o, ho, hoy⟩ := linked_bondEnd ho hy
    exact hs i hi o ho ((hix.trans (G.linked_mono _ sdiff_subset hxy)).trans hoy.symm)
  intro h i hi o ho hio
  let M := A \ (I ∪ O)
  let R := fun y ↦ ∃ x ∈ bondEnds G I, G.Linked M x y
  have inside (x) (hx : x ∈ bondEnds G I) : R x := ⟨x, hx, rfl⟩
  have outside (y) (hy : y ∈ bondEnds G O) : ¬ R y := by
    rintro ⟨x, hx, hxy⟩
    exact h x hx y hy hxy
  have hc : G.Compatible A R := by
    intro e he
    by_cases hb : e ∈ I ∪ O
    · rcases mem_union.mp hb with hu | hu
      · exact propext (iff_of_true (inside _ ⟨e, hu, .inl rfl⟩) (inside _ ⟨e, hu, .inr rfl⟩))
      · exact propext (iff_of_false (outside _ ⟨e, hu, .inl rfl⟩) (outside _ ⟨e, hu, .inr rfl⟩))
    have he' := G.edge_linked M (mem_sdiff.mpr ⟨he, hb⟩)
    exact propext ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨x, hx, hx'.trans he'⟩,
      fun ⟨x, hx, hx'⟩ ↦ ⟨x, hx, hx'.trans he'.symm⟩⟩
  exact outside _ ⟨o, ho, .inl rfl⟩ ((G.eq_of_compatible A hc hio).mp (inside _ ⟨i, hi, .inl rfl⟩))

/-- Factorization across vertex cuts suffices for the screened cluster split. -/
theorem split_of_cut {w : Finset E → ℝ} (G : Network V E) (I O : Finset E)
    (factor : ∀ P X, Cut G P X → w (P ∪ X) * w ∅ = w P * w X) :
    Split w I O (picked G I) (screened G I O) where
  inner A hA _ i hi := mem_filter.mpr ⟨(upper_subsets hA).1 hi, i, hi, rfl⟩
  sub A _ _ := picked_subset G I A
  outer A _ hs := by
    refine disjoint_left.mpr ?_
    intro o hp ho
    obtain ⟨i, hi, h⟩ := (mem_filter.mp hp).2
    exact hs i hi o ho h
  stable A _ _ X hX :=
    picked_stable subset_union_left (union_subset (picked_subset G I A) (hX.trans sdiff_subset))
  factor _ _ _ _ hX := factor _ _ (picked_cut hX)

end StatMech.Tiles.Occupation
