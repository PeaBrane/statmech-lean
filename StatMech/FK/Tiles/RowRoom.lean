module

public import StatMech.FK.Tiles.ProjectedBand

/-!
# Period bounds for all surviving box centers

A central lift of the initial stencil need not have room for a wide diagonal
collar. Bound the signed rows before each split and include the half-width
and the collar explicitly. The bound is independent of the period at fixed
mesh and depth. Separate tests concern the walls, points and strings.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame
open Inventory Inventory.Projected

/-- Sufficient lower threshold for the period. The current rows are bounded
by `J`, and a band has integer half-width of magnitude at most `w`. -/
def rowThreshold (r w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, J => max (2 * (2 * (J + w) + 8 * r + 12))
      (rowThreshold r w d (3 * J + 2 * w))

/-- Room for the current chart and both descendants down to depth `d`. -/
def RowRoom {ι : Type} (M r w d : ℕ) (a : ι → ℤ) : Prop :=
  ∃ J : ℕ, (∀ i, |a i| ≤ (J : ℤ)) ∧ rowThreshold r w d J < M

variable {M n r w d : ℕ} {B : BoxFrame M} {U : Projected} {t k : ℤ} {c : Bool}

theorem RowRoom.pull {ι κ : Type} {a : ι → ℤ} (h : RowRoom M r w d a) (f : κ → ι) :
    RowRoom M r w d (fun i ↦ a (f i)) := by
  obtain ⟨J, ha, hm⟩ := h
  exact ⟨J, fun i ↦ ha (f i), hm⟩

namespace CenterRows

variable (z : B.CenterRows U n)

private theorem pivot_bound {J : ℕ} (hn : 0 < n) (h : ∀ i, |z.row i| ≤ (J : ℤ))
    (ht : ((t : ℝ) / n, c) ∈ U.copies) : |t| ≤ (J : ℤ) := by
  obtain ⟨i, hi, _⟩ := z.covers.unique _ ht
  have e : (z.row i : ℝ) / n = (t : ℝ) / n := congrArg Prod.fst hi
  have eq : z.row i = t := by
    exact_mod_cast (div_left_inj₀ (by positivity : (n : ℝ) ≠ 0)).mp e
  exact eq ▸ h i

/-- The signed chart test for the physical boxes at the chosen pivot. -/
theorem chart (hn : 0 < n) (h : RowRoom M r w (d + 1) z.row)
    (ht : ((t : ℝ) / n, c) ∈ U.copies) {l u : ℤ}
    (hl : t - w ≤ l) (hu : u ≤ t + w) (i : B.ι) : LatticeBand.InChart M r l u (z.row i) := by
  obtain ⟨J, rows, hm⟩ := h
  rw [rowThreshold, max_lt_iff] at hm
  have e := z.pivot_bound hn rows ht
  rw [abs_le] at e
  have a := rows i
  apply LatticeBand.InChart.of_bounds (B := (J : ℤ) + w) <;> omega

/-- The same threshold pays for either exterior product. The chosen seam
is within `w` of the pivot. Mirroring sends row `a` to `2*k - a`. -/
theorem next_room [NeZero M] (hn : 0 < n) (h : RowRoom M r w (d + 1) z.row)
    (ht : ((t : ℝ) / n, c) ∈ U.copies) (hk : |k - t| ≤ (w : ℤ))
    (s : Bool) (tags : List (FeatureLog M)) (room : ∀ i, 2 * |k - z.row i| < (M : ℤ)) :
    RowRoom M r w d (z.bandSide hn s tags room).row := by
  obtain ⟨J, rows, hm⟩ := h
  rw [rowThreshold, max_lt_iff] at hm
  have e := z.pivot_bound hn rows ht
  refine ⟨3 * J + 2 * w, ?_, hm.2⟩
  rintro (i | i)
  · change |z.row i.val| ≤ _
    have := rows i.val
    omega
  change |2 * k - z.row i.val| ≤ _
  have := rows i.val
  rw [abs_le] at hk e this ⊢
  omega

end CenterRows
end StatMech.Tiles.Diagram.BoxFrame

namespace StatMech.Tiles.AngularFamily.MedianBand
open Diagram Diagram.Inventory Diagram.Inventory.Projected Diagram.BoxFrame

/-- The period bound supplies the chart at this pivot and is inherited by
the two actual children with one fewer split. The model is only needed to
identify the resulting products. The chart itself uses only the period and row bounds. -/
theorem chart_products {ν : Type*} {F : AngularFamily ν} {p : ν} {d n r M : ℕ} [NeZero M]
    {U : Projected} {c : Bool} {t m : ℤ} {B : BoxFrame M}
    (h : F.MedianBand n r p d U t (t - m) (t + m) c) (hn : 0 < n)
    (z : B.CenterRows U n) (bound : RowRoom M r m.natAbs (d + 1) z.row) :
    ∃ chart : ∀ i, LatticeBand.InChart M r (t - m) (t + m) (z.row i),
      ∀ {tags : List (FeatureLog M)} (model : B.DiagonalModel U n r (t - m) (t + m) tags),
      let sides := h.products hn z chart model
      RowRoom M r m.natAbs d sides.1.row ∧ RowRoom M r m.natAbs d sides.2.1.row := by
  have ht : ((t : ℝ) / n, c) ∈ U.copies := by
    obtain ⟨xs, ys, eq, _⟩ := h.pivot
    simp [eq]
  have chart := z.chart hn bound ht (l := t - m) (u := t + m) (by omega) (by omega)
  have room (k : ℤ) (hk : k = t - m ∨ k = t + m) (i : B.ι) :
      2 * |k - z.row i| < (M : ℤ) := by
    have hp := h.band.pivot
    have hc := chart i
    unfold LatticeBand.InChart at hc
    rw [abs_eq_max_neg]
    omega
  refine ⟨chart, ?_⟩
  intro tags model
  exact ⟨z.next_room hn bound ht (by rw [abs_le]; omega) true
      (DiagonalModel.lowerTags (t - m) tags) (room _ (.inl rfl)),
    z.next_room hn bound ht (by rw [abs_le]; omega) false
      (DiagonalModel.upperTags (t - m) tags) (room _ (.inr rfl))⟩

end StatMech.Tiles.AngularFamily.MedianBand
