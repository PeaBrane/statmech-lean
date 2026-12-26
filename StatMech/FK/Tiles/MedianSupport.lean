module

public import StatMech.FK.Tiles.PivotSources
public import StatMech.FK.Tiles.RowRoom

/-!
# Support of the two physical median products

Choose the integer pivot from the live inventory before asking for the local diagonal
model. The parent row budget supplies the model's center lifts. Both products use the
same partition of the feature labels and inherit the budget for the remaining depth.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.AngularFamily
open Diagram Diagram.Inventory Diagram.Inventory.Projected Diagram.BoxFrame
open Diagram.BoxFrame.DiagonalModel

variable {ν : Type*} {F : AngularFamily ν} {p : ν} {c : Bool} {M n r : ℕ} [NeZero M]

/-- The two physical children, with their projected inventories and the support
guarantees for the next split. The support radius can be chosen after the cut. -/
structure MedianSupport (n r w d : ℕ) (B L R : BoxFrame M) (U V : Projected) where
  lower : L.CenterRows U n
  upper : R.CenterRows V n
  lowerRoom : RowRoom M r w d lower.row
  upperRoom : RowRoom M r w d upper.row
  sources : B.boxes.HasSources → L.boxes.HasSources ∧ R.boxes.HasSources
  growth : ∀ a j, BoxSupported a j B.terms →
    BoxSupported a (2 * j) L.terms ∧ BoxSupported a (2 * j) R.terms
  band : PlacedBand r B.terms L.terms R.terms

/-- Choose the upper median and the signed cuts before the period or the physical
realization. It suffices to test the parent model at those cuts. The row budget
supplies its center lifts and no tests are imposed on either child. -/
theorem Active.medianSupport (h : F.Active p c) (seed : F.GridSeeds n)
    (width : F.width = bandWidth n F.gap) (hn : 0 < n)
    (fine : 8 * (8 * (r : ℝ) + 16) ≤ n * F.gap) :
    ∃ d U t, F.Live p (d + 1) U ∧ U.Safe F.gap ∧
      let m := bandRows n F.gap
      let lo := t - m
      let hi := t + m
      F.MedianBand n r p d U t lo hi c ∧
      ∀ {M : ℕ} [NeZero M] {B : BoxFrame M} {tags : List (FeatureLog M)} (z : B.CenterRows U n),
        RowRoom M r m.natAbs (d + 1) z.row →
        ((∀ i, LatticeBand.CenterLift U n r lo hi (B.boxes.center i)) →
          B.DiagonalModel U n r lo hi tags) →
        Nonempty (MedianSupport n r m.natAbs d B
          (B.bandSide lo true (lowerTags lo tags)) (B.bandSide hi false (upperTags lo tags))
          (U.child true ((lo : ℝ) / n)) (U.child false ((hi : ℝ) / n))) := by
  obtain ⟨d, U, x, live, safe, mid, rfl⟩ := h
  obtain ⟨t, _, split⟩ := live.medianBand safe mid seed width hn fine
  refine ⟨d, U, t, live, safe, split, ?_⟩
  intro M inst B tags z room test
  obtain ⟨chart, next⟩ := split.chart_products hn z room
  have model := test (z.centerLift chart)
  let sides := split.products hn z chart model
  exact ⟨⟨sides.1, sides.2.1, (next model).1, (next model).2,
    fun src ↦ ⟨model.bandSide_sources split.band (.inl rfl) true _ src,
      model.bandSide_sources split.band (.inr rfl) false _ src⟩,
    fun _ _ support ↦ ⟨B.bandSide_support _ _ _ support, B.bandSide_support _ _ _ support⟩,
    sides.2.2⟩⟩

/-- Obtain the growth and band fields of `TorusStencil.LatticeData` at an active node.
The local tests identify the three combinations with a parent and its actual products.
Specialize the radius to the lattice support width times `r` and choose the placed band. -/
theorem Active.growth_band {D : ν → Comb M} (h : F.Active p c) (seed : F.GridSeeds n)
    (width : F.width = bandWidth n F.gap) (hn : 0 < n)
    (fine : 8 * (8 * (r : ℝ) + 16) ≤ n * F.gap)
    (tests : ∀ d U (t : ℤ), F.Live p (d + 1) U → U.Safe F.gap → Median U ((t : ℝ) / n, c) →
      let m := bandRows n F.gap
      let lo := t - m
      let hi := t + m
      ∃ (B : BoxFrame M) (tags : List (FeatureLog M)) (z : B.CenterRows U n),
        RowRoom M r m.natAbs (d + 1) z.row ∧
        ((∀ i, LatticeBand.CenterLift U n r lo hi (B.boxes.center i)) →
          B.DiagonalModel U n r lo hi tags) ∧
        D p = B.terms ∧
        D (F.child p true) = (B.bandSide lo true (lowerTags lo tags)).terms ∧
        D (F.child p false) = (B.bandSide hi false (upperTags lo tags)).terms) :
    (∀ a j, BoxSupported a j (D p) → ∀ s, BoxSupported a (2 * j) (D (F.child p s))) ∧
      Nonempty (PlacedBand r (D p) (D (F.child p true)) (D (F.child p false))) := by
  obtain ⟨d, U, t, live, safe, split, build⟩ := h.medianSupport seed width hn fine
  obtain ⟨B, tags, z, room, test, parent, left, right⟩ := tests d U t live safe split.pivot
  obtain ⟨result⟩ := build z room test
  constructor
  · intro a j support s
    rw [parent] at support
    cases s
    · rw [right]
      exact (result.growth a j support).2
    rw [left]
    exact (result.growth a j support).1
  rw [parent, left, right]
  exact ⟨result.band⟩

end StatMech.Tiles.AngularFamily
