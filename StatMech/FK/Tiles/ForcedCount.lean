module

public import StatMech.FK.Tiles.Checker

/-!
# Counting prescribed pairs along walls

Follow each bank forward, switching banks at a tip. This permutes the wall flags even when
a wall winds around the torus. The high-to-low and low-to-high transitions therefore balance.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ}

/-- Each prescribed pair accounts for two wall flags. Each mark or tip accounts for one more. -/
theorem forced_card_eq (hD : D.Regular r) :
    #{f | D.wall f} = 2 * D.forced.card + #{f | D.Mark f} + D.tipEnds.card := by
  -- Reverse the step across an occupied corner to make an involution.
  let swapBank (f : Flag M) := if D.wall f ∧ D.wall (along f 1) then opp (along f 1) else f
  have inv : Function.Involutive swapBank := by
    intro f
    by_cases h : D.wall f ∧ D.wall (along f 1)
    · have rev : along (opp (along f 1)) 1 = opp f := by
        rw [along_opp_along, sub_self, along_zero]
      simp [swapBank, h.1, h.2, rev, hD.wall_opp, opp_opp]
    · simp [swapBank, h]
  let advance := (inv.toPerm swapBank).trans (Function.Involutive.toPerm opp opp_opp)
  let highWall (f : Flag M) : ℕ := if D.wall f ∧ D.high f then 1 else 0
  have step (f : Flag M) :
      (if D.wall f then 1 else 0) + highWall f =
        2 * (if f ∈ D.forced then 1 else 0) + (if D.Mark f then 1 else 0) +
          (if f ∈ D.tipEnds then 1 else 0) + highWall (advance f) := by
    change _ = _ + highWall (opp (swapBank f))
    cases hw : D.wall f with
    | false => simp [highWall, swapBank, forced, Mark, tipEnds, hw, hD.wall_opp]
    | true =>
      cases hn : D.wall (along f 1) with
      | false =>
        simp [highWall, swapBank, forced, Mark, tipEnds, hw, hn, hD.wall_opp,
          (hD.tip f hw (.inl hn)).2]
      | true =>
        cases hi : D.high f <;> cases hj : D.high (along f 1) <;>
          simp [highWall, swapBank, forced, Mark, tipEnds, hw, hn, hi, hj, opp_opp]
  have total := sum_congr (s₁ := univ) rfl (fun f _ ↦ step f)
  simp only [sum_add_distrib, ← mul_sum, advance.sum_comp highWall] at total
  simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using
    Nat.add_right_cancel total

/-- Marks and tips suffice to bound the flags outside prescribed pairs. -/
theorem forced_card (hD : D.Regular r) :
    #{f | D.wall f} ≤ 2 * D.forced.card + #{f | D.Mark f} + D.tipEnds.card :=
  (forced_card_eq hD).le

end StatMech.Tiles.Diagram
