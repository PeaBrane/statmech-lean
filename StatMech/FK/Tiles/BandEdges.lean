module

public import StatMech.FK.Tiles.WallWitness
import Mathlib.Tactic.FinCases

/-!
# Edges of a diagonal half of the torus

The open half omits both diagonal seams. An undirected edge belongs to this half if
one of its two tiles does. This partitions edges under reflection, including at both
seams, where exactly two of the four sides leaving a corner belong to each half.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

/-- Retain the edge whenever either incident tile is in the open half. -/
def bandEdge (k : ZMod M) (lower : Bool) (f : Flag M) : Prop :=
  bandHalf k lower f ∨ bandHalf k lower (opp f)

theorem bandEdge_opp (k : ZMod M) (lower : Bool) (f : Flag M) :
    bandEdge k lower (opp f) ↔ bandEdge k lower f := by
  rw [bandEdge, opp_opp, or_comm, bandEdge]

theorem bandHeight_diagCorner (k : ZMod M) (lower : Bool) (v : Tile M) :
    bandHeight k lower (diagCorner k v) = -bandHeight k lower v := by
  cases lower <;> simp [bandHeight, diagCorner] <;> ring

variable [NeZero M]

theorem bandHalf_diagCorner (k : ZMod M) (lower : Bool) (v : Tile M)
    (h₀ : (bandHeight k lower v).val ≠ 0) (h₁ : 2 * (bandHeight k lower v).val ≠ M) :
    bandHalf k lower (diagCorner k v, 0) ↔ ¬bandHalf k lower (v, 0) := by
  have hp := ZMod.val_pos.mp (Nat.pos_of_ne_zero h₀)
  have ht := ZMod.val_lt (bandHeight k lower v)
  simp only [bandHalf, bandHeight_diagCorner, ZMod.neg_val, ite_eq_right hp]
  omega

private def inBand (z : ZMod M) : Prop := 0 < z.val ∧ 2 * z.val < M

variable (hM : 4 ≤ M) (hev : Even M)
include hM hev

-- The two descriptions use opposite endpoints of a unit step in the height coordinate.
private theorem adjacent (x y : ZMod M) (h : y = x + 1) :
    (inBand x ∨ inBand y ↔ 2 * x.val < M) ∧
    (inBand y ∨ inBand x ↔ 0 < y.val ∧ 2 * y.val ≤ M) := by
  subst y
  have h₁ : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
  have hx := ZMod.val_lt x
  obtain ⟨n, hn⟩ := hev
  unfold inBand
  by_cases hc : x.val + (1 : ZMod M).val < M
  · rw [ZMod.val_add_of_lt hc]
    omega
  rw [ZMod.val_add_of_le (le_of_not_gt hc)]
  omega

private theorem adjacent_neg (x y : ZMod M) (h : y = x + 1) :
    inBand (-x) ∨ inBand (-y) ↔ ¬(inBand x ∨ inBand y) := by
  rw [(adjacent hM hev x y h).1, (adjacent hM hev (-y) (-x) (by rw [h]; ring)).2]
  by_cases hx : x = 0
  · simp [hx]
    omega
  rw [ZMod.neg_val, ite_eq_right hx]
  have hp := ZMod.val_pos.mpr hx
  have ht := ZMod.val_lt x
  omega

/-- Diagonal reflection exchanges the two sets of edges, even at the periodic seam. -/
theorem bandEdge_diagFlag (k : ZMod M) (lower : Bool) (f : Flag M) :
    bandEdge k lower (diagFlag k f) ↔ ¬bandEdge k lower f := by
  have step : bandHeight k lower (opp f).1 = bandHeight k lower f.1 + 1 ∨
      bandHeight k lower f.1 = bandHeight k lower (opp f).1 + 1 := by
    obtain ⟨⟨x, y⟩, d⟩ := f
    cases lower <;> fin_cases d <;> simp [bandHeight, opp, move, dir] <;> ring_nf <;> simp
  unfold bandEdge
  rw [← (BankReflection.diagonal k).swap f]
  simp only [bandHalf, diagFlag, bandHeight_diagCorner]
  rcases step with h | h
  · exact adjacent_neg hM hev _ _ h
  exact or_comm.trans ((adjacent_neg hM hev _ _ h).trans (not_congr or_comm))

omit hM hev in
private def rising (lower : Bool) (a : Fin 4) : Prop :=
  if lower then a = 0 ∨ a = 3 else a = 1 ∨ a = 2

omit hM hev [NeZero M] in
private theorem side_heights (k : ZMod M) (lower : Bool) (v : Tile M) (a : Fin 4) :
    let z := bandHeight k lower v
    bandEdge k lower (sideAt v a) ↔
      inBand z ∨ inBand (if rising lower a then z + 1 else z - 1) := by
  change inBand (bandHeight k lower (sideAt v a).1) ∨
    inBand (bandHeight k lower (opp (sideAt v a)).1) ↔ _
  cases lower <;> fin_cases a <;>
    simp [rising, sideAt, opp, dir, move, bandHeight] <;> ring_nf <;> exact or_comm

private theorem side_criterion (k : ZMod M) (lower : Bool) (v : Tile M) (a : Fin 4) :
    let z := bandHeight k lower v
    bandEdge k lower (sideAt v a) ↔
      if rising lower a then 2 * z.val < M else 0 < z.val ∧ 2 * z.val ≤ M := by
  refine (side_heights k lower v a).trans ?_
  split
  · exact (adjacent hM hev _ _ rfl).1
  exact (adjacent hM hev _ _ (sub_add_cancel _ _).symm).2

/-- Away from the seams all four incident edges have the same status as the corner. -/
theorem bandEdge_sideAt (k : ZMod M) (lower : Bool) (v : Tile M) (a : Fin 4)
    (h₀ : (bandHeight k lower v).val ≠ 0) (h₁ : 2 * (bandHeight k lower v).val ≠ M) :
    bandEdge k lower (sideAt v a) ↔ bandHalf k lower (v, 0) := by
  refine (side_criterion hM hev k lower v a).trans ?_
  simp only [bandHalf]
  split <;> omega

/-- An off-seam corner is retained exactly when all four incident edges are retained. -/
theorem bandHalf_iff_all_bandEdge (k : ZMod M) (lower : Bool) (v : Tile M)
    (h₀ : (bandHeight k lower v).val ≠ 0) (h₁ : 2 * (bandHeight k lower v).val ≠ M) :
    bandHalf k lower (v, 0) ↔ ∀ a, bandEdge k lower (sideAt v a) :=
  ⟨fun h a ↦ (bandEdge_sideAt hM hev k lower v a h₀ h₁).mpr h,
    fun h ↦ (bandEdge_sideAt hM hev k lower v 0 h₀ h₁).mp (h 0)⟩

/-- At the main seam the lower half takes east and south, the upper half north and west. -/
theorem bandEdge_sideAt_zero (k : ZMod M) (lower : Bool) (v : Tile M) (a : Fin 4)
    (h : (bandHeight k lower v).val = 0) :
    bandEdge k lower (sideAt v a) ↔ if lower then a = 0 ∨ a = 3 else a = 1 ∨ a = 2 := by
  refine (side_criterion hM hev k lower v a).trans ?_
  simp [h, rising, show 0 < M by omega]

/-- The directions at the seam half a period away are reversed. -/
theorem bandEdge_sideAt_far (k : ZMod M) (lower : Bool) (v : Tile M) (a : Fin 4)
    (h : 2 * (bandHeight k lower v).val = M) :
    bandEdge k lower (sideAt v a) ↔ if lower then a = 1 ∨ a = 2 else a = 0 ∨ a = 3 := by
  refine (side_criterion hM hev k lower v a).trans ?_
  have hp : 0 < (bandHeight k lower v).val := by omega
  simp [h, hp, rising]
  cases lower <;> fin_cases a <;> decide

end StatMech.Tiles.Diagram
