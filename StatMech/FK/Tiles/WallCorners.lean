module

public import StatMech.FK.Tiles.Checker
import Mathlib.Tactic.FinCases

/-!
# Counting corners incident to walls

Every corner on a wall has two incident wall sides or a side ending there.
The resulting bound on vacant corners uses only agreement between the two banks.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {r : ℕ}

private theorem count_incident_le (s : Finset (Flag M)) :
    (∑ v : Tile M, #{a | sideAt v a ∈ s}) ≤ #s := by
  calc
    _ = #{p : Flag M | sideAt p.1 p.2 ∈ s} := by
      conv_rhs => rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter]
    _ ≤ #s := by
      refine card_le_card_of_injOn (fun p ↦ sideAt p.1 p.2) ?_ ?_
      · exact fun _ hp ↦ (mem_filter.mp hp).2
      · intro p _ q _ e
        exact Prod.ext (sideAt_inj.mp e).1 (sideAt_inj.mp e).2

private theorem corner_count (hw : ∀ f, D.wall (opp f) = D.wall f) (v : Tile M) :
    2 ≤ (if v ∈ D.vacant then 2 else 0) +
      #{a | sideAt v a ∈ univ.filter (fun f ↦ D.wall f)} +
      #{a | sideAt v a ∈ D.tipEnds} := by
  by_cases hv : v ∈ D.vacant
  · rw [ite_eq_left hv]
    omega
  rw [ite_eq_right hv, zero_add]
  obtain ⟨a, ha⟩ : ∃ a, D.wall (sideAt v a) := by simpa [vacant] using hv
  have ha' : sideAt v a ∈ univ.filter (fun f ↦ D.wall f) := mem_filter.mpr ⟨mem_univ _, ha⟩
  cases h : D.wall (along (sideAt v a) 1) with
  | false =>
    show 1 + 1 ≤ _ + _
    refine Nat.add_le_add ?_ ?_
    · exact one_le_card.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha'⟩⟩
    · exact one_le_card.mpr ⟨a, by simp [tipEnds, ha, h]⟩
  | true =>
    have step : along (sideAt v a) 1 = opp (sideAt v (a + 2)) := by
      obtain ⟨x, y⟩ := v
      fin_cases a <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
        simp [along, sideAt, dir, opp, move, sub_eq_add_neg]
    rw [step, hw] at h
    have ne : ∀ d : Fin 4, d ≠ d + 2 := by decide
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha'⟩, a + 2,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩, ne a⟩

/-- Twice the number of nonvacant corners is bounded by the number of wall flags plus the
number of terminal flags. -/
theorem vacant_card (hD : D.Regular r) :
    2 * Fintype.card (Tile M) ≤ 2 * D.vacant.card + #{f | D.wall f} + D.tipEnds.card := by
  have h := sum_le_sum (s := univ) fun v _ ↦ corner_count hD.wall_opp v
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, sum_add_distrib,
    sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_comm #D.vacant] at h
  exact h.trans (add_le_add (add_le_add le_rfl (count_incident_le _)) (count_incident_le _))

end StatMech.Tiles.Diagram
