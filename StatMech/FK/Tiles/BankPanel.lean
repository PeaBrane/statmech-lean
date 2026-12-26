module

public import StatMech.FK.Tiles.BankChart
import StatMech.FK.Tiles.ArcStrings

/-!
# Walls and checker colours at a marked bank

The closed half-box in the frame of a mark meets the wall only along its floor.
In the same frame a checker corner on the floor is selected by the flag to its left.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {D : Diagram M} {f : Flag M}

/-- Every bottom edge on the floor is a wall, and every other edge in the panel is free. -/
theorem mark_panel (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) : Panel D f r := by
  rintro ⟨x, y⟩ hx h₀ hy a
  simp only [abs_le] at hx h₀ hy ⊢
  constructor
  · intro hw
    have hn : Near (4 * r) f.1 (place f (x, y)) := by
      rw [← show place f (0, 0) = f.1 from congrArg Prod.fst (lift_zero f)]
      exact near_place (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have hM := hD.size
    obtain ⟨k, hk, h⟩ := hD.straight f (lift f (x, y) a) hf.1 hw hn
    rw [abs_le] at hk
    rcases h with h | h
    · rw [along_eq_lift] at h
      obtain ⟨e, ha⟩ := lift_inj h (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
      exact ⟨congrArg Prod.snd e, ha⟩
    rw [opp_along_eq_lift] at h
    have e := (lift_inj h (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)).1
    have : y = -1 := congrArg Prod.snd e
    omega
  rintro ⟨rfl, rfl⟩
  rw [← along_eq_lift]
  exact hD.mark_tip f hf x (by omega) (by omega)

private theorem east_colour (he : Even M) (f : Flag M) (t : ℤ × ℤ) :
    colour he (lift f t 0) = parity he f + ((t.1 + t.2 : ℤ) : ZMod 2) := by
  -- Travel along the bank, turn once, then travel up the column.
  have h : lift f t 0 =
      along (pass (checker he (colour he (along f t.1))) (along f t.1)) t.2 := by
    rw [pass_checker]
    have hs : ∀ c : Fin 4, c + 1 + 1 = c + 2 := by decide
    refine Prod.ext (Prod.ext ?_ ?_) (by simp [lift, along]) <;>
      simp only [lift, place, along, move, hs, Int.cast_add, add_assoc]
  rw [h, colour_along, colour_pass, colour_along, parity, Int.cast_add]
  ac_rfl

/-- Primal corners correspond to colour zero on the east flag in any rotated frame. -/
theorem colours (he : Even M) (f : Flag M) : Colours he f := by
  intro t
  have eq : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  have val : (((t.1 + t.2 : ℤ) : ZMod 2).val : ℤ) = (t.1 + t.2) % 2 :=
    ZMod.val_intCast (n := 2) _
  rw [east_colour, eq, Primal, ← val]
  exact ⟨fun h ↦ ZMod.val_injective _ (by omega), fun h ↦ by rw [h]⟩

/-- The floor corner at index `j` uses the bottom flag of the tile at index `j - 1`. -/
theorem floor_colour (he : Even M) (f : Flag M) (j : ℤ) :
    Primal (parity he f) (j, 0) ↔ colour he (along f (j - 1)) = 0 := by
  rw [colours he f (j, 0), east_colour, colour_along, parity]
  rw [add_zero, Int.cast_sub, Int.cast_one, sub_eq_add_neg,
    show -(1 : ZMod 2) = 1 by decide, add_assoc, add_comm (1 : ZMod 2)]

end StatMech.Tiles.BankChart
