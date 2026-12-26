module

public import StatMech.FK.Tiles.AxisCensusTree
public import StatMech.FK.Tiles.BandCensus

/-!
# Slit censuses along diagonal paths

The two exteriors partition the intervals before each retained interval doubles.
At the next split the parent model must use the actual doubled list of tags.
This keeps the same original costs through every step, including repeated or zero costs.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles
open Diagram

namespace Diagram.BoxFrame
open WallInterval FeatureLog FeatureCopy DiagonalModel

variable {M n r d : ℕ} [NeZero M] {p q : BoxFrame M} {P : Inventory.Projected}
  {lo hi t : ℤ} {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs ys : List (FeatureLog M)} {S : Finset (WallInterval M)} {A : WallInterval M → SlitCopy M}

namespace DiagonalModel

variable (m : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)
  (z : SharedCopies E G T F p.terms xs)
  (hc : ∀ a, ∀ ha : a ∈ p.terms, (z.record a ha).Census r S A)

include m h hc in
/-- The mean number of intervals is unchanged. Complementarity is needed only on
the parent slits, even though the two periodic half tests use different cuts. -/
theorem band_card_add :
    (bandCopies S lo true).card + (bandCopies S hi false).card = 2 * S.card := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ z.nonempty
  have c := hc a ha
  have left := (m.clear h (.inl rfl) true a ha).double_separated c.separated c.wall
  have right := (m.clear h (.inr rfl) false a ha).double_separated c.separated c.wall
  have split : bandRetained S hi false = S.filter fun s ↦ ¬bandHalf lo true s.origin :=
    filter_congr fun _ hs ↦ ((m.placedBand h).gap a ha).slit_partition c.wall hs
  calc
    _ = 2 * (bandRetained S lo true).card + 2 * (bandRetained S hi false).card :=
      congrArg₂ Nat.add left.card right.card
    _ = _ := by rw [← mul_add, split, bandRetained, card_filter_add_card_filter_not]

include m h hc in
/-- Each child has one common record for the entire product. All three lists are
the retained occurrences followed by their mirrors, in order. The upper child
uses the complementary lower test on tags and the upper reflection on sites. -/
theorem band_side_census (side : Bool) :
    let k : ZMod M := if side then lo else hi
    let keep := if side then lowerTags lo xs else upperTags lo xs
    let C := (p.bandSide k side keep).terms
    let R := bandCopies S k side
    R.card = 2 * (bandRetained S k side).card ∧ R.card ≤ 2 * S.card ∧
    ∃ w : SharedCopies E G T F C (copies (diagFlag k) keep),
      w.points = doubled (diagCorner k) (diagFlag k)
        (z.points.filter fun x ↦ decide (x.tag ∈ keep)) ∧
      w.tips = doubled (opp ∘ diagFlag k) (diagFlag k)
        (z.tips.filter fun x ↦ decide (x.tag ∈ keep)) ∧
      w.fragments = doubled (opp ∘ diagFlag k) (diagFlag k)
        (z.fragments.filter fun x ↦ decide (x.tag ∈ keep)) ∧
      ∀ b, ∀ hb : b ∈ C, b.2.Regular r ∧
        (w.record b hb).Census r R (SlitCopy.bandLabels S k side A) := by
  intro k keep C R
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ z.nonempty
  have c := hc a ha
  have card : R.card = 2 * (bandRetained S k side).card := by
    cases side
    · exact ((m.clear h (.inr rfl) false a ha).double_separated c.separated c.wall).card
    exact ((m.clear h (.inl rfl) true a ha).double_separated c.separated c.wall).card
  refine ⟨card, card.le.trans (Nat.mul_le_mul_left _ (card_filter_le _ _)), ?_⟩
  have both := m.band_census h ha c
  let pair := m.bandChildCopies h ha (z.record a ha)
  have regular := (m.placedBand h).regular
  cases side
  · exact ⟨pair.2, rfl, rfl, rfl, fun b hb ↦
      ⟨(regular b (List.mem_append_right _ hb)).1, both.2 b hb⟩⟩
  exact ⟨pair.1, rfl, rfl, rfl, fun b hb ↦
    ⟨(regular b (List.mem_append_left _ hb)).1, both.1 b hb⟩⟩

end DiagonalModel

/-- A path of physical products at one mesh and clearance scale. Its endpoint
includes the exact tag list, so each next model uses the preceding split. -/
inductive BandPath (n r : ℕ) (root : BoxFrame M) (start : List (FeatureLog M)) :
    ℕ → BoxFrame M → List (FeatureLog M) → Prop where
  | refl : BandPath n r root start 0 root start
  | step {d : ℕ} {p : BoxFrame M} {xs : List (FeatureLog M)} {P : Inventory.Projected}
      {t lo hi : ℤ} (prev : BandPath n r root start d p xs)
      (m : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi) (side : Bool) :
      BandPath n r root start (d + 1)
        (p.bandSide (if side then lo else hi) side
          (if side then lowerTags lo xs else upperTags lo xs))
        (copies (diagFlag (if side then lo else hi))
          (if side then lowerTags lo xs else upperTags lo xs))

omit [NeZero M] in
/-- Count the actual tags after all filters and reflections, with multiplicities. -/
theorem BandPath.length_le (path : BandPath n r p xs d q ys) :
    ys.length ≤ xs.length * 2 ^ d := by
  induction path with
  | refl => simp
  | @step d p ys P t lo hi prev m h side ih =>
    have size : (if side then lowerTags lo ys else upperTags lo ys).length ≤ ys.length := by
      cases side <;> exact List.filter_sublist.length_le
    rw [copies, List.length_append, List.length_map, pow_succ, ← mul_assoc, mul_two]
    exact Nat.add_le_add (size.trans ih) (size.trans ih)

/-- Every descendant has a common census at the original scale. The interval
bound depends only on the initial count and depth, independently of the number
of assignments in any of the intervening norm products. -/
theorem BandPath.census (path : BandPath n r p xs d q ys) (z : SharedCopies E G T F p.terms xs)
    (hc : ∀ a, ∀ ha : a ∈ p.terms, a.2.Regular r ∧ (z.record a ha).Census r S A) :
    ∃ (R : Finset (WallInterval M)) (B : WallInterval M → SlitCopy M)
      (w : SharedCopies E G T F q.terms ys), R.card ≤ S.card * 2 ^ d ∧
      ∀ b, ∀ hb : b ∈ q.terms, b.2.Regular r ∧ (w.record b hb).Census r R B := by
  induction path with
  | refl => exact ⟨S, A, z, by simp, hc⟩
  | @step d p xs P t lo hi prev m h side ih =>
    obtain ⟨R, B, w, bound, census⟩ := ih
    obtain ⟨_, size, u, _, _, _, child⟩ :=
      m.band_side_census h w (fun a ha ↦ (census a ha).2) side
    refine ⟨_, _, u, ?_, child⟩
    rw [pow_succ, ← mul_assoc, mul_comm _ 2]
    exact size.trans (Nat.mul_le_mul_left 2 bound)

end Diagram.BoxFrame

namespace TorusStencil
open Diagram.BoxFrame

/-- From the original wall through the axis folds and then the diagonal products,
one depth bound controls both the slit count and the list of all costs. The band
path starts with precisely the inventory at the end of the axis history. -/
theorem band_census_path {t : TorusStencil} {lam : ℝ} {J r n d : ℕ} {f g : Flag t.M}
    (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b f g)
    (G : ℝ → ℝ) (T F : Flag t.M → ℝ) {S : Finset (WallInterval t.M)}
    (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S)
    {cut : List Bool → Seam t.M} {u : List Bool} {ds : List (Seam t.M × Bool)}
    (hc : Trace.ClearPast (t.initial lam G T F) r cut u)
    (ht : ((t.initial lam G T F).node cut u).ClearAlong r ds)
    {q : BoxFrame t.M} {ys : List (FeatureLog t.M)}
    (path : BandPath n r (((t.initial lam G T F).node cut u).follow ds)
      ((initialInventory G T F hg S).follow (branchCuts cut u ++ ds)).logs d q ys) :
    let depth := u.length + ds.length + d
    ys.length ≤ (t.D.featureLogs G T F).length * 2 ^ depth ∧
    ∃ (R : Finset (WallInterval t.M)) (B : WallInterval t.M → SlitCopy t.M)
      (w : SharedCopies t.D G T F q.terms ys), R.card ≤ S.card * 2 ^ depth ∧
      ∀ b, ∀ hb : b ∈ q.terms, b.2.Regular r ∧ (w.record b hb).Census r R B := by
  obtain ⟨realized, slits, logs⟩ := axis_census_path hg G T F hs hw hc ht
  obtain ⟨z, _, _, _, census⟩ := realized.copies
  obtain ⟨R, B, w, size, final⟩ :=
    path.census z (fun a ha ↦ ⟨realized.regular a ha, census a ha⟩)
  dsimp only
  refine ⟨?_, R, B, w, ?_, final⟩
  · rw [pow_add, ← mul_assoc]
    exact path.length_le.trans (Nat.mul_le_mul_right _ logs)
  rw [pow_add, ← mul_assoc]
  exact size.trans (Nat.mul_le_mul_right _ slits)

end TorusStencil
end StatMech.Tiles
