module

public import StatMech.FK.Tiles.BankSeparation
public import StatMech.FK.Tiles.BankSupport
public import StatMech.FK.Tiles.PointRegions
public import StatMech.FK.Tiles.TipSeparation

/-!
# Disjoint collars on a regular diagram

Use a full box at a point and a half-box on each marked bank. The latter distinction
allows both banks of a single mark to occur in the same product.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {r : ℕ} {D : Diagram M}

/-- Regularity supplies all three support and separation conditions. -/
theorem Regular.collarRegions (h : D.Regular r) : D.CollarRegions r (siteBox r) where
  contains := by
    rintro (f|v) hi
    · exact bank_contains h (by simpa [sites] using hi)
    · exact point_contains h
  separate := by
    rintro (f|v) hi (g|w) hj hne <;> simp [sites] at hi hj
    · exact bank_disjoint h hi hj (fun e ↦ hne (congrArg _ e))
    · exact (point_bank_disjoint h hj hi).symm
    · exact point_bank_disjoint h hi hj
    · exact point_disjoint h hi hj (fun e ↦ hne (congrArg _ e))
  tips := by
    rintro (f|v) hi
    · exact bank_tip_disjoint h (by simpa [sites] using hi)
    · exact point_tip_disjoint h (by simpa [sites] using hi)

end StatMech.Tiles.Diagram
