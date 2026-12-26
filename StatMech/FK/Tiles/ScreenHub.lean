module

public import StatMech.FK.Tiles.JointCut

/-!
# Screening in the presence of one wired vertex

A path through a common wire need not obstruct factorization. Separate its incidences
when exploring the inner clusters and retain the original graph for the FK weights.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.Occupation

variable {E V : Type}

/-- Give each incidence at `z` a private leaf, even the two ends of a loop. -/
def detach (G : Network V E) (z : V) : Network (V ⊕ (E × Bool)) E where
  src e := if G.src e = z then .inr (e, false) else .inl (G.src e)
  dst e := if G.dst e = z then .inr (e, true) else .inl (G.dst e)

variable {G : Network V E} {z : V} {P X : Finset E}

/-- A cut after detachment permits exactly one possible common endpoint in the original
graph. Disjointness of the edge sets is still required, including for loops at `z`. -/
theorem cut_detach_iff :
    Cut (detach G z) P X ↔
      Disjoint P X ∧ ∀ y, y ∈ bondEnds G P → y ∈ bondEnds G X → y = z := by
  constructor
  · rintro ⟨U, hP, hX⟩
    refine ⟨disjoint_left.mpr fun e hp hx ↦ (hX e hx).1 (hP e hp).1, ?_⟩
    intro y hp hx
    by_contra hy
    have hin : Sum.inl y ∈ U := by
      obtain ⟨e, he, rfl | rfl⟩ := hp
      · simpa only [detach, ite_eq_right hy] using (hP e he).1
      · simpa only [detach, ite_eq_right hy] using (hP e he).2
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · exact (hX e he).1 (by simpa only [detach, ite_eq_right hy] using hin)
    · exact (hX e he).2 (by simpa only [detach, ite_eq_right hy] using hin)
  rintro ⟨hd, h⟩
  let U : Set (V ⊕ (E × Bool)) := {t | Sum.elim (· ∈ bondEnds G P) (fun eb ↦ eb.1 ∈ P) t}
  have inside (e) (he : e ∈ P) (b : Bool) (y) (hy : y = G.src e ∨ y = G.dst e) :
      (if y = z then Sum.inr (e, b) else Sum.inl y) ∈ U := by
    split
    · exact he
    · exact show y ∈ bondEnds G P from ⟨e, he, hy⟩
  have outside (e) (he : e ∈ X) (b : Bool) (y) (hy : y = G.src e ∨ y = G.dst e) :
      (if y = z then Sum.inr (e, b) else Sum.inl y) ∉ U := by
    split
    · exact disjoint_left.mp hd.symm he
    · exact fun hp ↦ ‹y ≠ z› (h y hp ⟨e, he, hy⟩)
  exact ⟨U, fun e he ↦ ⟨inside e he false _ (.inl rfl), inside e he true _ (.inr rfl)⟩,
    fun e he ↦ ⟨outside e he false _ (.inl rfl), outside e he true _ (.inr rfl)⟩⟩

/-- When only the two blocks are open, one common wire is harmless after detachment. -/
theorem screened_detach_of_joint [DecidableEq E] (hd : Disjoint P X)
    (h : ∀ y, y ∈ bondEnds G P → y ∈ bondEnds G X → y = z) :
    screened (detach G z) P X (P ∪ X) := by
  obtain ⟨U, hP, hX⟩ := cut_detach_iff.mpr ⟨hd, h⟩
  have hc : (detach G z).Compatible (P ∪ X) (· ∈ U) := by
    intro e he
    rcases mem_union.mp he with hp | hx
    · exact propext (iff_of_true (hP e hp).1 (hP e hp).2)
    · exact propext (iff_of_false (hX e hx).1 (hX e hx).2)
  intro i hi o ho hio
  exact (hX o ho).1 (((detach G z).eq_of_compatible _ hc hio).mp (hP i hi).1)

/-- Explore with private leaves at `z`. The split uses the original FK mass for all real
activities and cluster weights, with no correction factor for the common vertex. -/
theorem split_detach [Fintype E] [DecidableEq E] [Fintype V] (G : Network V E)
    (v : E → ℝ) (q : ℝ) (z : V) (I O : Finset E) :
    Split (G.fkMass v q) I O (picked (detach G z) I) (screened (detach G z) I O) := by
  apply split_of_cut
  intro P X hcut
  obtain ⟨hd, h⟩ := cut_detach_iff.mp hcut
  exact joint_factor v q z hd h

end StatMech.Tiles.Occupation
