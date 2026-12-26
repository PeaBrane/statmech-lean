module

public import StatMech.FK.Tiles.Occupation
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Ordered minors of occupation tables

The reduction to extreme patterns in Chang, Liu, Ma and Xu's three-dimensional Ising CFT
(`UniqueCFT.Analysis.OddsExtreme`, revision 556d506) motivates these two hypotheses.
For bond occupations the four functions theorem passes the lattice condition to the table
after summing over all unspecified bonds.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles.Occupation

variable {E : Type} [Fintype E] [DecidableEq E] {w : Finset E → ℝ} {I O : Finset E}

/-- For disjoint blocks the union of the two prescribed traces realizes the entry. -/
theorem table_pos (hw : ∀ A, 0 < w A) (disj : Disjoint I O) (a b : Finset E) :
    0 < table w I O a b := by
  refine sum_pos (fun A _ ↦ hw A) ⟨(a ∩ I) ∪ (b ∩ O), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · simp [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp disj.symm]
  · simp [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp disj]

/-- Ordered minors follow from the lattice condition even if the two blocks overlap. -/
theorem table_ordered (hw : ∀ A, 0 ≤ w A)
    (lattice : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B)) :
    Ordered (table w I O) := by
  intro a u b v hau hbv
  have hi : a ∩ I ⊆ u ∩ I := inter_subset_inter_right hau
  have ho : b ∩ O ⊆ v ∩ O := inter_subset_inter_right hbv
  unfold table
  refine (four_functions_theorem w w w w hw hw hw hw lattice _ _).trans ?_
  refine mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ ↦ hw A)
    (sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ ↦ hw A)
    (sum_nonneg fun A _ ↦ hw A) (sum_nonneg fun A _ ↦ hw A)
  · intro S hS
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_infs.mp hS
    obtain ⟨ha, hv⟩ := (mem_filter.mp hA).2
    obtain ⟨hu, hb⟩ := (mem_filter.mp hB).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [inter_inter_distrib_right, ha, hu, inter_eq_left.mpr hi]
    · rw [inter_inter_distrib_right, hv, hb, inter_eq_right.mpr ho]
  · intro S hS
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_sups.mp hS
    obtain ⟨ha, hv⟩ := (mem_filter.mp hA).2
    obtain ⟨hu, hb⟩ := (mem_filter.mp hB).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [union_inter_distrib_right, ha, hu, union_eq_right.mpr hi]
    · rw [union_inter_distrib_right, hv, hb, union_eq_left.mpr ho]

end StatMech.Tiles.Occupation
