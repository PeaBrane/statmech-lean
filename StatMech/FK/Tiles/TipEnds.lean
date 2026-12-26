module

public import StatMech.FK.Tiles.TipChart
import StatMech.FK.Tiles.BankEndpoints

/-!
# Endpoints of the checker edges at a slit tip

The west turn of a tile determines its corner. At a split corner we stop on
the floor flag of the same bank. Elsewhere a turn to the north can cross a
free edge to reach the usual corner representative.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

variable {M r : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

private theorem west_port (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (col : BankChart.Colours hD.even f) (t : ℤ × ℤ)
    (hx : |t.1| ≤ 2 * r) (hy : |t.2| ≤ 2 * r) :
    D.port cap (checker hD.even 0) (lift f t 2) =
      vertex D cap hD.even f (west (BankChart.parity hD.even f) t) := by
  obtain ⟨x, y⟩ := t
  by_cases hp : Primal (BankChart.parity hD.even f) (x, y)
  · rw [west, BankChart.west, ite_eq_left hp]
    by_cases hs : Split (x, y)
    · have h : y = 0 := hs.1
      subst y
      rw [BankChart.west_turn hD hc col, ite_eq_left hp]
      simp [vertex, side, hs, along_eq_lift]
    simp [vertex, side, hs, BankChart.vertex]
  rw [west, BankChart.west, ite_eq_right hp, BankChart.west_turn hD hc col, ite_eq_right hp]
  by_cases hs : Split (x, y + 1)
  · have h : y = -1 := by
      have : y + 1 = 0 := hs.1
      omega
    subst y
    simp [vertex, side, Split, hs.2, opp_along_eq_lift]
  have hw : D.wall (lift f (x, y) 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hw := (pan _ hx hy 1).mp h
    simp at hw
    simp only [Split] at hs
    omega
  have hu : Primal (BankChart.parity hD.even f) (x, y + 1) := by
    have := ZMod.val_lt (BankChart.parity hD.even f)
    simp only [Primal] at hp ⊢
    omega
  simp only [vertex, side, hs, ite_false, BankChart.vertex]
  rw [BankChart.west_turn hD hc col, ite_eq_left hu]
  have step : opp (lift f (x, y) 1) = lift f (x, y + 1) 3 := by
    rw [opp_lift, show (x, y) + dir 1 = (x, y + 1) by ext <;> simp [dir]]
    rfl
  exact port_eq hD.wall_opp hc (.inl (.inr ⟨hw, step.symm⟩))

private theorem east_eq_west (b : ZMod 2) (t : ℤ × ℤ) :
    east b t = west b (t.1 + 1, t.2) := by
  have h : BankChart.east b t = BankChart.west b (t.1 + 1, t.2) := by
    have := ZMod.val_lt b
    unfold BankChart.east BankChart.west
    split_ifs <;> first | rfl | simp only [Primal] at *; omega
  rw [east, west, h]
  rfl

-- The scale and tip assumptions enter through the panel, as in the other chart fields.
set_option linter.unusedVariables false in
/-- Every checker edge in the tip square joins the two prescribed sectors
of its diagonal, in either order. -/
theorem tip_ends (hr : 8 ≤ r) (hD : D.Regular r) (ht : f ∈ D.tipEnds) (hc : D.Caps cap)
    (pan : Panel D f r) (col : BankChart.Colours hD.even f) (t : ℤ × ℤ) (hs : Strip r t) :
    BankChart.Ends (D.network cap (checker hD.even 0)) (place f t)
      (vertex D cap hD.even f (west (BankChart.parity hD.even f) t))
      (vertex D cap hD.even f (east (BankChart.parity hD.even f) t)) := by
  obtain ⟨hx, hy⟩ := hs
  have hx' : |t.1 + 1| ≤ 2 * r := by
    rw [abs_le]
    rw [abs_lt] at hx
    omega
  have hw : D.wall (lift f t 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hw := (pan _ hx.le hy.le 0).mp h
    simp at hw
  have step : D.port cap (checker hD.even 0) (lift f t 0) =
      D.port cap (checker hD.even 0) (lift f (t.1 + 1, t.2) 2) := by
    have eq : opp (lift f t 0) = lift f (t.1 + 1, t.2) 2 := by
      rw [opp_lift, show t + dir 0 = (t.1 + 1, t.2) by ext <;> simp [dir], zero_add]
    exact port_eq hD.wall_opp hc (.inl (.inr ⟨hw, eq.symm⟩))
  rw [east_eq_west, ← west_port hD hc pan col t hx.le hy.le,
    ← west_port hD hc pan col (t.1 + 1, t.2) hx' hy.le, ← step]
  exact BankChart.frame_ends hD hc _ f t

end StatMech.Tiles.TipChart
