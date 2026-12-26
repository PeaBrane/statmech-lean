module

public import StatMech.FK.Tiles.PivotSources
public import StatMech.FK.Tiles.ProtectedRows

/-!
# Source separation in diagonal products

In a regular diagram the source of each box keeps its center away from points and walls.
This works for every assignment, including the independent choices in a norm product.
Bounding the reference strings together with the occupied rows lets the same period
threshold pay for the full diagonal model at the next pivot in either product.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame
open Inventory Inventory.Projected Inventory.Projected.LatticeBand FeatureLog

variable {M n r : ℕ} {B : BoxFrame M} {U : Projected} {t lo hi k : ℤ}
  {xs ys : List (FeatureLog M)}

/-- A point or wall within three tiles of the center would be within five of a source
of that very term. The strict inequality `5 < 4 * r` covers the half-open point square. -/
theorem separated_of_sources (hr : 2 ≤ r) (src : B.boxes.HasSources)
    (reg : ∀ d ∈ B.terms, d.2.Regular r) :
    ∀ d ∈ B.terms, ∀ v, d.2.Point v ∨ (∃ a, d.2.wall (v, a)) →
      ∀ i, ¬Near 3 (B.boxes.center i) v := by
  intro d hd v hv i hn
  have h := reg d hd
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (B.perm.mem_iff.mp hd)
  obtain ⟨f, hf, hs⟩ := src.source i x
  have near : Near 5 v f.1 := near_add (near_symm hn) hf
  rcases hv with hp | ⟨a, hw⟩
  · obtain ⟨j, k, hj, hk, he⟩ := near
    rw [abs_le] at hj hk
    exact hs (h.point_wall v f hp j k (by omega) (by omega) (by omega) (by omega) he).2
  obtain ⟨j, k, hj, hk, he⟩ := near_symm near
  exact Bool.eq_false_iff.mp (h.source_far f (v, a) hs ⟨j, k, by omega, by omega, he⟩).1 hw

namespace DiagonalModel

/-- For physical boxes, a chart of the center rows and tests on the reference term
suffice once all terms are regular. Extra sources outside the boxes must be protected. -/
theorem of_centerRows (hr : 2 ≤ r) (src : B.boxes.HasSources)
    (reg : ∀ d ∈ B.terms, d.2.Regular r) (rows : B.CenterRows U n)
    (chart : ∀ i, InChart M r lo hi (rows.row i))
    (walls : ∀ f, (B.boxes.diagram 0).wall f → NearProtected U n r lo hi f.1)
    (points : ∀ v, (B.boxes.diagram 0).Point v → NearProtected U n r lo hi v)
    (sources : ∀ f, (B.boxes.diagram 0).source f ≠ none →
      NearProtected U n r lo hi f.1 ∨ ∃ i, Near 2 (B.boxes.center i) f.1)
    (strings : ∀ f, (B.boxes.diagram 0).string f ≠ 0 →
      ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧ InChart M r lo hi z)
    (labels : (B.boxes.diagram 0).Carries xs)
    (sites : ∀ x ∈ xs, NearProtected U n r lo hi x.site.1) :
    B.DiagonalModel U n r lo hi xs :=
  ⟨reg, separated_of_sources hr src reg, rows.centerLift chart, walls, points, sources,
    strings, labels, sites⟩

/-- The two exterior products inherit separation even with arbitrary off-wall tags. -/
theorem bandSide_separated [NeZero M] (z : B.DiagonalModel U n r lo hi xs)
    (h : U.LatticeBand n r t lo hi) (hr : 2 ≤ r) (src : B.boxes.HasSources)
    (hk : k = lo ∨ k = hi) (s : Bool) (ys : List (FeatureLog M)) :
    let C := B.bandSide k s ys
    ∀ d ∈ C.terms, ∀ v, d.2.Point v ∨ (∃ a, d.2.wall (v, a)) →
      ∀ i, ¬Near 3 (C.boxes.center i) v :=
  separated_of_sources hr (z.bandSide_sources h hk s ys src)
    fun d hd ↦ ((z.ready h hk s ys).bounds d hd).1

end DiagonalModel

variable {w d : ℕ} {s : Bool}

private theorem exterior_zero (B : BoxFrame M) (k : ZMod M) (s : Bool) :
    (B.exterior k s).diagram 0 = B.boxes.diagram 0 := by
  let S := fun i ↦ bandHalf k s (B.boxes.center i, 0)
  change B.boxes.diagram (B.boxes.extend S 0) = _
  apply congrArg
  funext i
  unfold Boxes.extend
  split <;> rfl

/-- One bound for all occupied rows and the signed lifts of nonzero reference strings.
Strings need room at the opposite seams but need not avoid the cut itself. -/
def DiagonalRoom (B : BoxFrame M) (U : Projected) (n r w d : ℕ) : Prop :=
  ∃ J : ℕ, (∀ z : ℤ, U.GridRow n z → |z| ≤ (J : ℤ)) ∧
    (∀ f, (B.boxes.diagram 0).string f ≠ 0 →
      ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧ |z| ≤ (J : ℤ)) ∧ rowThreshold r w d J < M

namespace DiagonalRoom

theorem grid (room : B.DiagonalRoom U n r w d) : U.GridRoom n M r w d := by
  obtain ⟨J, grid, _, period⟩ := room
  exact ⟨J, fun z ↦ grid z.val z.property, period⟩

/-- A common chart for all reference strings at a pivot in the inventory. -/
theorem strings (room : B.DiagonalRoom U n r w (d + 1)) (ht : U.GridRow n t)
    (hl : t - w ≤ lo) (hu : hi ≤ t + w) (f) (hf : (B.boxes.diagram 0).string f ≠ 0) :
    ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧ InChart M r lo hi z := by
  obtain ⟨J, grid, strings, period⟩ := room
  obtain ⟨z, hz, hJ⟩ := strings f hf
  have pt := grid t ht
  rw [abs_le] at pt
  rw [rowThreshold, max_lt_iff] at period
  refine ⟨z, hz, ?_⟩
  apply InChart.of_bounds (B := (J : ℤ) + w) <;> omega

/-- Both reference assignments extend by zero. Each child string thus comes from a
reference string of the parent with signed row `z` or `2 * k - z`. -/
theorem bandSide (room : B.DiagonalRoom U n r w (d + 1)) (ht : U.GridRow n t)
    (hk : |k - t| ≤ (w : ℤ)) (s : Bool) (ys : List (FeatureLog M)) :
    (B.bandSide k s ys).DiagonalRoom (U.child s ((k : ℝ) / n)) n r w d := by
  obtain ⟨J, grid, strings, period⟩ := room
  have pt := grid t ht
  rw [abs_le] at pt hk
  rw [rowThreshold, max_lt_iff] at period
  refine ⟨3 * J + 2 * w, ?_, ?_, period.2⟩
  · intro z hz
    rcases hz.child_cases with h | h
    · have := grid _ h
      omega
    have := grid _ h
    rw [abs_le] at this ⊢
    omega
  intro f hf
  change bandString k s ((B.exterior k s).diagram 0) ((B.exterior k s).diagram 0) f ≠ 0 at hf
  rw [exterior_zero, bandString] at hf
  split at hf
  · obtain ⟨z, hz, hJ⟩ := strings _ hf
    exact ⟨z, hz, by omega⟩
  obtain ⟨z, hz, hJ⟩ := strings _ hf
  refine ⟨2 * k - z, ?_, by rw [abs_le] at hJ ⊢; omega⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hz, diagFlag, diagCorner]
  ring

end DiagonalRoom

namespace DiagonalModel

variable [NeZero M]

private theorem source_half {D : Diagram M} {a : ZMod M} {f : Flag M}
    (reg : D.Regular r) (clear : BandClear a s r D) (hf : D.source f ≠ none)
    (he : bandEdge a s f) : bandHalf a s f := by
  rcases he with he | he
  · exact he
  have ho : D.source (opp f) ≠ none := by rwa [reg.source_opp]
  apply clear.ball (.inr (.inl ho)) he
  have h : ∀ i : Fin 4, |(dir i).1| ≤ 1 ∧ |(dir i).2| ≤ 1 := by decide
  apply near_symm
  exact ⟨_, _, (h f.2).1.trans (by omega), (h f.2).2.trans (by omega), rfl⟩

/-- A retained source keeps its protected witness or a retained center. This also
accounts for sources on the reference term that are independent of the box choices. -/
theorem bandSide_source_cover {l b : ℤ} (z : B.DiagonalModel U n r lo hi xs)
    (h : U.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi) (s : Bool)
    (ys : List (FeatureLog M))
    (chart : ∀ a : ℤ, (a : ℝ) / n ∈ (U.child s ((k : ℝ) / n)).solid → InChart M r l b a) :
    let C := B.bandSide k s ys
    ∀ f, (C.boxes.diagram 0).source f ≠ none →
      NearProtected (U.child s ((k : ℝ) / n)) n r l b f.1 ∨ ∃ i, Near 2 (C.boxes.center i) f.1 := by
  intro C
  let covered := fun v ↦ NearProtected (U.child s ((k : ℝ) / n)) n r l b v ∨
    ∃ i, Near 2 (C.boxes.center i) v
  have href : (B.boxes.productWeight 0, B.boxes.diagram 0) ∈ B.terms :=
    B.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  have reg := z.regular _ href
  have clear := z.clear h hk s _ href
  have pair (f : Flag M) (hf : (B.boxes.diagram 0).source f ≠ none) (he : bandEdge k s f) :
      covered f.1 ∧ covered (diagCorner k f.1) := by
    have half := source_half reg clear hf he
    rcases z.sources f hf with hp | ⟨i, hi⟩
    · have hc := h.nearProtected_pair hk hp half chart
      exact ⟨.inl hc.1, .inl hc.2⟩
    have keep : bandHalf k s (B.boxes.center i, 0) := by
      apply clear.ball (.inr (.inl hf)) half
      obtain ⟨a, b, ha, hb, he⟩ := near_symm hi
      have := reg.pos
      exact ⟨a, b, by omega, by omega, he⟩
    exact ⟨.inr ⟨.inl ⟨i, keep⟩, hi⟩, .inr ⟨.inr ⟨i, keep⟩, near_diagCorner k hi⟩⟩
  intro f hf
  change bandSource k s ((B.exterior k s).diagram 0) ((B.exterior k s).diagram 0) f ≠ none at hf
  rw [exterior_zero, bandSource] at hf
  split at hf
  · rename_i he
    exact (pair f hf he).1
  rename_i he
  have hm : 4 ≤ M := by have := reg.pos; have := reg.size; omega
  have hs : (B.boxes.diagram 0).source (diagFlag k f) ≠ none := by
    intro e
    exact hf (by rw [e, Option.map_none])
  have hp := (pair _ hs ((bandEdge_diagFlag hm reg.even k s f).mpr he)).2
  simpa only [diagFlag, diagCorner_involutive k f.1] using hp

/-- Either actual norm product has a diagonal model at every possible next pivot.
The tags are those of the same split as `placedBand`. All support and separation
tests descend from the parent and the common period bound. -/
theorem next_model {m : ℤ} (z : B.DiagonalModel U n r (t - m) (t + m) xs)
    (h : U.LatticeBand n r t (t - m) (t + m)) (hr : 2 ≤ r) (hn : 0 < n)
    (src : B.boxes.HasSources) (rows : B.CenterRows U n)
    (room : B.DiagonalRoom U n r m.natAbs (d + 2)) (ht : U.GridRow n t) (s : Bool) :
    let k := if s then t - m else t + m
    let Q := U.child s ((k : ℝ) / n)
    let ys := if s then lowerTags (t - m) xs else upperTags (t - m) xs
    let C := B.bandSide k s ys
    Nonempty (C.CenterRows Q n) ∧ C.boxes.HasSources ∧ C.DiagonalRoom Q n r m.natAbs (d + 1) ∧
      ∀ t' : ℤ, Q.GridRow n t' →
        C.DiagonalModel Q n r (t' - m) (t' + m) (copies (diagFlag k) ys) := by
  intro k Q ys C
  have hk : k = t - m ∨ k = t + m := by unfold k; split <;> simp
  have window (i : B.ι) : 2 * |k - rows.row i| < (M : ℤ) := by
    have hz := room.grid.chart ht (lo := t - m) (hi := t + m) (by omega) (by omega)
      (show U.GridRow n (rows.row i) from
        (rows.covers.all i).imp_right fun hi ↦ ⟨rows.tag i, hi⟩)
    have := h.pivot
    unfold InChart at hz
    rw [abs_eq_max_neg]
    omega
  let nextRows : C.CenterRows Q n := rows.bandSide hn s ys window
  have nextSrc := z.bandSide_sources h hk s ys src
  have nextRoom := room.bandSide ht (k := k) (by rw [abs_le]; omega) s ys
  refine ⟨⟨nextRows⟩, nextSrc, nextRoom, ?_⟩
  intro t' ht'
  have chart (a : ℤ) (ha : Q.GridRow n a) : InChart M r (t' - m) (t' + m) a :=
    nextRoom.grid.chart ht' (by omega) (by omega) ha
  have hc := (z.next_protected h room.grid ht s).2 t' ht'
  have href : (C.boxes.productWeight 0, C.boxes.diagram 0) ∈ C.terms :=
    C.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  exact of_centerRows hr nextSrc (fun d hd ↦ ((z.ready h hk s ys).bounds d hd).1) nextRows
    (fun i ↦ chart _ ((nextRows.covers.all i).imp_right fun hi ↦ ⟨nextRows.tag i, hi⟩))
    (hc.walls _ href) (hc.points _ href)
    (z.bandSide_source_cover h hk s ys fun i hi ↦ chart i (.inl hi))
    (nextRoom.strings ht' (by omega) (by omega)) (hc.labels _ href) hc.sites

end DiagonalModel
end StatMech.Tiles.Diagram.BoxFrame
