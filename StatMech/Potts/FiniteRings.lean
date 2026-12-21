module

public import StatMech.Potts.DyadicFlood

/-! Each fixed volume supports every ring of positive width. The infimum
over volumes, absent here, is essential in the plane comparison. -/
public section
noncomputable section
open Classical Finset

namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Reveal

theorem freeRing_pos (m n : ℕ) (hn : 4 ≤ n) :
    0 < event (shutLaw (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ)
      (bandEvent (dualNet m) (faceLayer m) n (shellRadius n)) := by
  let D := bandEdges (dualNet m) (faceLayer m) n (shellRadius n)
  have sep : Disjoint {x | shellRadius n ≤ faceLayer m x} {x | faceLayer m x ≤ n} := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (show n < shellRadius n by unfold shellRadius; omega).not_ge (le_trans hx hy)
  have hD : bandEvent (dualNet m) (faceLayer m) n (shellRadius n) D :=
    success_of_separator _ _ _ (Set.Subset.refl _) sep
      (interface_subset_bandEdges _ _ (Set.Subset.refl _) sep)
  have shutD : shut Dᶜ D := inter_compl _
  unfold shutLaw
  rw [condition_event]
  refine div_pos ?_ (shut_pos _)
  rw [event_sum]
  apply sum_pos'
  · intro A _
    split
    · exact Weight.prob_nonneg _ _
    exact le_rfl
  refine ⟨D, mem_univ _, ?_⟩
  rw [ite_eq_left (And.intro shutD hD), Weight.prob]
  apply mul_pos (inv_pos.mpr (squareFK m).total_pos)
  exact mul_pos (prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num)) (pow_pos (by norm_num) _)

/-- The scale range is finite here. The constant is allowed to depend on m. -/
theorem finite_freeRings (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ FreeRings δ 4 m := by
  let p := fun n : ℕ ↦ event (shutLaw (bandEdges (dualNet m) (faceLayer m) n (shellRadius n))ᶜ)
    (bandEvent (dualNet m) (faceLayer m) n (shellRadius n))
  let s := Icc 4 (m+4)
  have hs : s.Nonempty := ⟨4, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s p hs
  exact ⟨p i, freeRing_pos m i (mem_Icc.mp hi).1,
    fun n hn hm ↦ hmin n (mem_Icc.mpr ⟨hn, by omega⟩)⟩

end StatMech.ThreeState.SquareBox.Increasing
