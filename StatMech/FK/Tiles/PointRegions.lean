module

public import StatMech.FK.Tiles.CollarBox

/-!
# Separation of the boxes at distant points

The radius `2 * r - 1` leaves room for a bank box even on the strict side of the
half-open square in `Regular.point_wall`.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {r : ℕ} {D : Diagram M}

/-- All switches used by the small loops around a point lie inside its box. -/
theorem point_contains (hD : D.Regular r) {v : Tile M} :
    D.siteSupport r (.inr v) ⊆ pointBox r v := by
  intro t ht
  rw [siteSupport] at ht
  obtain ⟨_, S, -, hS, f, hf, rfl⟩ := (mem_filter.mp ht).2
  obtain ⟨-, a, b, ha, hb, e⟩ := hS.2.1 f hf
  have := hD.pos
  exact mem_filter.mpr ⟨mem_univ _, a, b, by omega, by omega, e⟩

/-- Distinct distant points have disjoint boxes. -/
theorem point_disjoint (hD : D.Regular r) {v w : Tile M} (hv : D.Point v) (hw : D.Point w)
    (hne : v ≠ w) : Disjoint (pointBox r v) (pointBox r w) := by
  refine disjoint_left.mpr fun t ht ht' ↦ hne (hD.point_point v w hv hw ?_)
  obtain ⟨a, b, ha, hb, e⟩ := near_add (near_of_pointBox ht) (near_symm (near_of_pointBox ht'))
  exact ⟨a, b, by omega, by omega, e⟩

private theorem no_wall_near_pointBox (hD : D.Regular r) {v t : Tile M} {f : Flag M}
    (hv : D.Point v) (ht : t ∈ pointBox r v) (hn : Near (2 * r) t f.1) : ¬D.wall f := by
  obtain ⟨a, b, ha, hb, e⟩ := near_add (near_of_pointBox ht) hn
  have := hD.pos
  rw [abs_le] at ha hb
  exact Bool.eq_false_iff.mp (hD.point_wall v f hv a b (by omega) (by omega) (by omega)
    (by omega) e).1

/-- The box of a distant point misses either bank at a mark. -/
theorem point_bank_disjoint (hD : D.Regular r) {v : Tile M} {f : Flag M} (hv : D.Point v)
    (hf : D.Mark f) : Disjoint (pointBox r v) (bankBox r f) := by
  exact disjoint_left.mpr fun _ ht ht' ↦
    no_wall_near_pointBox hD hv ht (near_symm (near_of_bankBox ht')) hf.1

/-- No small arc counted at a tip uses a switch inside a distant point's box. -/
theorem point_tip_disjoint (hD : D.Regular r) {v : Tile M} (hv : D.Point v) :
    Disjoint (pointBox r v) (D.strandSupport (D.AtTip r)) := by
  refine disjoint_left.mpr fun t ht ht' ↦ ?_
  obtain ⟨_, S, -, ⟨hs, f, hf, _, -, hw, -⟩, g, hg, rfl⟩ := (mem_filter.mp ht').2
  obtain ⟨a, b, ha, hb, e⟩ := hs g hg f hf
  exact no_wall_near_pointBox hD hv ht ⟨a, b, by omega, by omega, e⟩ hw

end StatMech.Tiles.Diagram
