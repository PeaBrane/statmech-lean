module

public import StatMech.FK.Tiles.WallWitness
import Mathlib.Tactic.FinCases

/-!
# Strings and vacant sides at the retained features of a diagonal band

The margins put every incident edge of a distant point and every marked stem in
the retained half. The two terms used in a norm can differ away from these edges.
Ruling out additional charged points, in particular at the seams, is separate.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {k l : ZMod M} {s : Bool} {D E A B : Diagram M}
  {V : Finset (Tile M)} {v : Tile M} {f : Flag M}

/-- Points and marked banks kept on one side of the band have a full tile of clearance. -/
structure BandMargins (k : ZMod M) (s : Bool) (D : Diagram M) (V : Finset (Tile M)) : Prop where
  points : ∀ v ∈ V, D.Point v ∧ bandInterior k s (v, 0)
  marks : ∀ f, D.Mark f → bandHalf k s f → bandInterior k s f

omit [NeZero M] in
theorem bandInterior.mem_half (h : bandInterior k s f) : bandHalf k s f := by
  unfold bandInterior at h
  unfold bandHalf
  omega

/-- On protected points the complementary filter used in counting is exactly the upper half.
The equivalence need not hold for arbitrary tiles near the antipodal seams. -/
theorem upper_points_eq (hp : ∀ v, D.Point v →
    (bandInterior k true (v, 0) ∧ ¬bandHalf l false (v, 0)) ∨
    (bandInterior l false (v, 0) ∧ ¬bandHalf k true (v, 0))) :
    ((univ.filter D.Point).filter fun v ↦ ¬bandHalf k true (v, 0)) =
    ((univ.filter D.Point).filter fun v ↦ bandHalf l false (v, 0)) := by
  ext v
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun hv ↦ ?_
  rcases hp v hv with ⟨hi, hn⟩ | ⟨hi, hn⟩
  · exact iff_of_false (not_not.mpr hi.mem_half) hn
  exact iff_of_true hn hi.mem_half

/-- The two subsets used for counting points have margins at their respective diagonals. -/
theorem WallGap.bandMargins (hw : D.WallGap k l) (hp : ∀ v, D.Point v →
    (bandInterior k true (v, 0) ∧ ¬bandHalf l false (v, 0)) ∨
    (bandInterior l false (v, 0) ∧ ¬bandHalf k true (v, 0))) :
    BandMargins k true D ((univ.filter D.Point).filter fun v ↦ bandHalf k true (v, 0)) ∧
    BandMargins l false D ((univ.filter D.Point).filter fun v ↦ ¬bandHalf k true (v, 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact ⟨hv.1, ((hp v hv.1).resolve_right fun h ↦ h.2 hv.2).1⟩
  · intro g hg hs
    exact ((hw g hg.1).resolve_right fun h ↦ h.2 hs).1
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact ⟨hv.1, ((hp v hv.1).resolve_left fun h ↦ hv.2 h.1.mem_half).1⟩
  · intro g hg hs
    exact ((hw g hg.1).resolve_left fun h ↦ h.2 hs).1

/-- Only the tile index enters the half test, so it also separates reflected corners. -/
theorem BandMargins.points_apart (h : BandMargins k s D V) (hv : v ∈ V) :
    diagCorner k v ∉ V :=
  fun hr ↦ bandHalf_apart k s (v, 0) (h.points v hv).2.mem_half (h.points _ hr).2.mem_half

private theorem bandInterior.incident (h : bandInterior k s (v, 0)) (a : Fin 4) :
    bandHalf k s (sideAt v a) ∧ bandHalf k s (opp (sideAt v a)) := by
  refine ⟨h.near (near_sideAt le_rfl v a), h.near ?_⟩
  have e : (opp (sideAt v a)).1 = (sideAt v (a + 1)).1 := by
    fin_cases a <;> simp [opp, sideAt, dir, move, sub_eq_add_neg]
  rw [e]
  exact near_sideAt le_rfl v _

/-- Both copies of a retained point stay free of walls. The seed of `copyWalls` must
also keep source edges away from these points, but can have sources elsewhere. -/
theorem BandMargins.free (h : BandMargins k s D V)
    (ho : ∀ f, D.wall (opp f) = D.wall f)
    (hw : E.wall = (D.copyWalls k (bandHalf k s) E).wall)
    (hs : ∀ v ∈ V, ∀ a, E.source (sideAt v a) = none ∧
      E.source (diagFlag k (opp (sideAt v a))) = none)
    (hv : v ∈ V) (u : Tile M) (hu : u ∈ [v, diagCorner k v]) (a : Fin 4) :
    E.wall (sideAt u a) = false ∧ E.source (sideAt u a) = none := by
  have patch (g : Flag M) (hg : bandHalf k s g) :
      E.wall g = D.wall g ∧ E.wall (diagFlag k g) = D.wall g := by
    rw [hw]
    simp [copyWalls, hg, bandHalf_apart k s g hg, diagFlag_involutive k g]
  obtain ⟨hp, hi⟩ := h.points v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨(patch _ (hi.incident a).1).1.trans (hp.2 a).1, (hs _ hv a).1⟩
  rw [sideAt_diagCorner]
  let b : Fin 4 := ![1, 0, 3, 2] a
  exact ⟨(patch _ (hi.incident b).2).2.trans ((ho _).trans (hp.2 b).1), (hs v hv b).2⟩

/-- In a mixed norm the two terms need agree with the reference diagram only locally.
The first supplies the original edges and the second supplies the reflected edges. -/
theorem BandStrings.of_bandParents (h : BandMargins k s D V)
    (ho : ∀ f, D.wall (opp f) = D.wall f)
    (hw : E.wall = (D.copyWalls k (bandHalf k s) E).wall)
    (hs : ∀ v ∈ V, ∀ a, E.source (sideAt v a) = none ∧
      E.source (diagFlag k (opp (sideAt v a))) = none)
    (hedge : ∀ f, (bandHalf k s f ∨ bandHalf k s (opp f)) →
      E.string f = A.string f ∧ E.string (diagFlag k f) = B.string f)
    (hagree : ∀ f, ((∃ v ∈ V, ∃ a, f = sideAt v a) ∨
      (∃ g, D.Mark g ∧ bandHalf k s g ∧ f = stem g)) →
      A.string f = D.string f ∧ B.string (opp f) = D.string (opp f))
    (hcover : ∀ v, E.Point v → v ∈ V ∨ diagCorner k v ∈ V) :
    BandStrings k D E (bandHalf k s) V := by
  have patch (f : Flag M) (hf : bandHalf k s f)
      (he : A.string f = D.string f ∧ B.string (opp f) = D.string (opp f)) :
      E.string f = D.string f ∧ E.string (diagFlag k (opp f)) = D.string (opp f) := by
    exact ⟨(hedge f (.inl hf)).1.trans he.1,
      (hedge (opp f) (.inr (by rwa [opp_opp]))).2.trans he.2⟩
  refine ⟨fun _ hv ↦ h.points_apart hv, hcover, fun _ hv ↦ h.free ho hw hs hv, ?_, ?_⟩
  · intro v hv a
    exact patch _ (((h.points v hv).2.incident a).1) (hagree _ (.inl ⟨v, hv, a, rfl⟩))
  intro f hm hf
  have hn : Near 1 f.1 (stem f).1 := near_along f (x := 1) (by simp)
  exact patch _ ((h.marks f hm hf).near hn) (hagree _ (.inr ⟨f, hm, hf, rfl⟩))

/-- A copied wall, absence of sources at the two images of each retained point, and
the edge copying rule reduce the band string conditions to coverage of child points. -/
theorem BandStrings.of_bandInterior (h : BandMargins k s D V)
    (ho : ∀ f, D.wall (opp f) = D.wall f)
    (hw : E.wall = (D.copyWalls k (bandHalf k s) E).wall)
    (hs : ∀ f, bandHalf k s f → D.source f = none →
      E.source f = none ∧ E.source (diagFlag k (opp f)) = none)
    (hedge : ∀ f, (bandHalf k s f ∨ bandHalf k s (opp f)) →
      E.string f = D.string f ∧ E.string (diagFlag k f) = D.string f)
    (hcover : ∀ v, E.Point v → v ∈ V ∨ diagCorner k v ∈ V) :
    BandStrings k D E (bandHalf k s) V := by
  refine of_bandParents h ho hw ?_ hedge (fun _ _ ↦ ⟨rfl, rfl⟩) hcover
  intro v hv a
  obtain ⟨hp, hi⟩ := h.points v hv
  exact hs _ (hi.incident a).1 (hp.2 a).2

end StatMech.Tiles.Diagram
