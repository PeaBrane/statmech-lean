module

public import StatMech.Potts.DualFlood
public import StatMech.FK.FillHoles

/-!
# Exterior records of a dual exploration

Each successful leaf fixes the entire reached set. Several leaves may give the same
set. Both the individual record and the event of a given reached set are stable under
arbitrary changes to the bonds between unvisited faces.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.DualFlood
open Reveal

variable {F E : Type*} [Fintype E] (D : Network F E) (S P : Set F)
  {H : Finset E → Prop} {V : Type*} {G : Network V E}

/-- Recover the unseen edges and the closed answers at any successful leaf. -/
theorem good_leaf (hg : (tree D S P).Good H) :
    ∃ N L, H = Answers N L ∧ Leaf D S P N L true := by
  refine paired_induction D S P (fun _ ↦ True)
    (fun T K _ ↦ T.GoodFrom K H → ∃ N L, H = Answers N L ∧ Leaf D S P N L true) ?_ ?_ hg
  · intro N L U flag h _ hf
    obtain ⟨rfl, he⟩ := hf
    exact ⟨N, L, he.symm, h⟩
  intro e l r J K op _ cl hf
  exact Or.elim hf cl op

omit [Fintype E] in
/-- The lower answers remain unchanged if we replace the interior of a compatible cut. -/
theorem Prefix.splice {N L : Finset E} (h : Prefix D S P N L) (C : G.WiredCut)
    (hi : ∀ e ∈ C.edges, D.src e ∉ reach D S L ∧ D.dst e ∉ reach D S L)
    {A : Finset E} (ha : Answers N L A) (X : Finset E) : Answers N L (C.splice X A) := by
  intro e he
  have ho : e ∉ C.edges := by
    intro hc
    exact (h.touched e he).elim (hi e hc).1 (hi e hc).2
  simpa only [Network.WiredCut.splice, mem_union, mem_inter, mem_sdiff, ho, and_false,
    false_or, not_false_eq_true, and_true] using ha e he

/-- A successful record opens the interface and puts no constraint on the interior
of any cut whose bonds lie between unvisited faces. -/
theorem good_splice (hg : (tree D S P).Good H) :
    ∃ L, Disjoint (reach D S L) P ∧ ∀ C : G.WiredCut,
      (∀ e ∈ C.edges, D.src e ∉ reach D S L ∧ D.dst e ∉ reach D S L) →
      ∀ A, H A → interface D (reach D S L) ⊆ A ∧ ∀ X, H (C.splice X A) := by
  obtain ⟨N, L, rfl, h⟩ := good_leaf D S P hg
  refine ⟨L, h.outcome.mp rfl, ?_⟩
  intro C hi A ha
  exact ⟨h.open_interface D S P rfl (Finset.Subset.refl _) ha, h.toPrefix.splice D S P C hi ha⟩

variable {A A' : Finset E} {B : Set F}

/-- Every edge crossing the final reached set is open, regardless of the order of queries. -/
theorem interface_subset_of_reach_eq (h : reach D S (univ \ A) = B) : interface D B ⊆ A := by
  subst B
  intro e he
  by_contra hn
  exact Across.not_closed D S (mem_filter.mp he).2 (mem_sdiff.mpr ⟨mem_univ _, hn⟩)

/-- Resampling any collection of bonds between unvisited faces preserves the reached set. -/
theorem reach_eq_of_agree (h : reach D S (univ \ A) = B)
    (agree : ∀ e ∉ D.inducedBonds Bᶜ, e ∈ A ↔ e ∈ A') :
    reach D S (univ \ A') = B := by
  have hs : S ⊆ B := by
    rw [← h]
    exact fun x hx ↦ ⟨x, hx, rfl⟩
  have sub : reach D S (univ \ A') ⊆ B := by
    apply reach_subset D S hs
    intro e he
    have hi : e ∉ D.inducedBonds Bᶜ := by
      intro hi
      obtain ⟨hx, hy⟩ := D.mem_inducedBonds.mp hi
      exact (mem_filter.mp he).2 (iff_of_false hx hy)
    exact (agree e hi).mp (interface_subset_of_reach_eq D S h he)
  -- New reachability is constant along each old closed edge. A changed edge lies
  -- outside the barrier, so neither endpoint can be newly reachable.
  have hc : D.Compatible (univ \ A) (fun y ↦ y ∈ reach D S (univ \ A')) := by
    intro e he
    apply propext
    by_cases hi : e ∈ D.inducedBonds Bᶜ
    · obtain ⟨hx, hy⟩ := D.mem_inducedBonds.mp hi
      exact iff_of_false (fun hx' ↦ hx (sub hx')) (fun hy' ↦ hy (sub hy'))
    by_contra ha
    exact Across.not_closed D S ha (mem_sdiff.mpr
      ⟨mem_univ _, fun ha' ↦ (mem_sdiff.mp he).2 ((agree e hi).mpr ha')⟩)
  refine Set.Subset.antisymm sub ?_
  rw [← h]
  rintro y ⟨x, hx, hxy⟩
  exact (D.eq_of_compatible _ hc hxy).mp ⟨x, hx, rfl⟩

/-- The event of reaching exactly `B` is an exterior event for any such cut. -/
theorem reach_splice_iff (C : G.WiredCut)
    (hi : ∀ e ∈ C.edges, D.src e ∉ B ∧ D.dst e ∉ B) (X A : Finset E) :
    reach D S (univ \ C.splice X A) = B ↔ reach D S (univ \ A) = B := by
  have agree : ∀ e ∉ D.inducedBonds Bᶜ, e ∈ C.splice X A ↔ e ∈ A := by
    intro e he
    have ho : e ∉ C.edges := fun hc ↦ he (D.mem_inducedBonds.mpr (hi e hc))
    simp [Network.WiredCut.splice, ho]
  exact ⟨fun h ↦ reach_eq_of_agree D S h agree,
    fun h ↦ reach_eq_of_agree D S h (fun e he ↦ (agree e he).symm)⟩

/-- The successful event is the union of the exterior records indexed by reached sets. -/
theorem success_iff_exists_reach (A : Finset E) :
    (tree D S P).success A ↔ ∃ B, Disjoint B P ∧ reach D S (univ \ A) = B := by
  rw [success_iff]
  simp

/-- The union is disjoint, even when several successful leaves have the same reached set. -/
theorem success_iff_existsUnique_reach (A : Finset E) :
    (tree D S P).success A ↔ ∃! B, Disjoint B P ∧ reach D S (univ \ A) = B := by
  rw [success_iff_exists_reach]
  exact ⟨fun ⟨B, hb, h⟩ ↦ ⟨B, ⟨hb, h⟩, fun _ h' ↦ h'.2.symm.trans h⟩, ExistsUnique.exists⟩

end StatMech.DualFlood
