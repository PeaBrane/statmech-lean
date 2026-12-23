module

public import StatMech.Percolation.InfiniteCuts.Defs

/-!
# Folding `ℤ^d` onto a cube

The cubes of side `n` with corners in `n ℤ^d` divide `ℤ^d` into cells. Reflections in the walls
between the cells fold `ℤ^d` onto the cell `{0, …, n - 1}^d`. On each cell the folding map preserves
edges, and it takes two neighbors in different cells to the same point of the outer layer.
-/

@[expose] public section
noncomputable section
open StatMech.CMR.Torus (grid unit)
namespace StatMech.CutCount.FoldMap

variable {d n : ℕ} {x y c : Fin d → ℤ}

theorem adj_iff : (grid d).Adj x y ↔
    ∃ i, (y i = x i + 1 ∨ x i = y i + 1) ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inl (by simp [unit]), fun j hj ↦ by simp [unit, hj.symm]⟩
    · exact ⟨i, Or.inr (by simp [unit]), fun j hj ↦ by simp [unit, hj.symm]⟩
  · rintro ⟨i, h | h, hj⟩
    · refine ⟨i, Or.inl (funext fun j ↦ ?_)⟩
      by_cases hij : j = i
      · subst hij
        simpa [unit] using h
      · simp [unit, Ne.symm hij, hj j hij]
    · refine ⟨i, Or.inr (funext fun j ↦ ?_)⟩
      by_cases hij : j = i
      · subst hij
        simpa [unit] using h
      · simp [unit, Ne.symm hij, hj j hij]

/-- The index of the cell of side `n` that contains `x`. -/
def cell (n : ℕ) (x : Fin d → ℤ) : Fin d → ℤ := fun i ↦ x i / n

/-- The folding map onto the cube `{0, …, n - 1}^d`. -/
def fold (n : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ if Even (x i / n) then x i % n else n - 1 - x i % n

/-- The symmetry of `ℤ^d` that takes the cube `{0, …, n - 1}^d` to the cell `c` and is inverse to
the folding map there. -/
def unfold (n : ℕ) (c y : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ if Even (c i) then n * c i + y i else n * c i + (n - 1 - y i)

theorem unfold_adj : (grid d).Adj (unfold n c x) (unfold n c y) ↔ (grid d).Adj x y := by
  rw [adj_iff, adj_iff]
  refine exists_congr fun i ↦ and_congr ?_ (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
  · unfold unfold
    split_ifs <;> omega
  · unfold unfold
    split_ifs <;> omega

theorem unfold_injective (n : ℕ) (c : Fin d → ℤ) : Function.Injective (unfold n c) := by
  intro x y h
  ext i
  have h' := congrFun h i
  unfold unfold at h'
  split_ifs at h' <;> omega

theorem fold_mem (hn : 0 < n) (x : Fin d → ℤ) : fold n x ∈ cube d n := by
  intro i
  have h1 := Int.emod_nonneg (x i) (by omega : (n : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (x i) (by omega : (0 : ℤ) < n)
  unfold fold
  split_ifs <;> omega

theorem unfold_fold (n : ℕ) (x : Fin d → ℤ) : unfold n (cell n x) (fold n x) = x := by
  ext i
  have h := Int.mul_ediv_add_emod (x i) n
  unfold unfold fold cell
  split_ifs <;> linarith

theorem cell_unfold (hy : y ∈ cube d n) (c : Fin d → ℤ) : cell n (unfold n c y) = c := by
  ext i
  obtain ⟨h1, h2⟩ := hy i
  have hn : (0 : ℤ) < n := by omega
  unfold cell unfold
  split_ifs
  · rw [Int.mul_add_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt h1 h2, add_zero]
  · rw [Int.mul_add_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

theorem fold_unfold (hy : y ∈ cube d n) (c : Fin d → ℤ) : fold n (unfold n c y) = y := by
  have h := unfold_fold n (unfold n c y)
  rw [cell_unfold hy] at h
  exact unfold_injective n c h

theorem mem_cube_mul (hn : 0 < n) {k : ℕ} : x ∈ cube d (k * n) ↔ cell n x ∈ cube d k := by
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · exact (Int.ediv_nonneg_iff_of_pos (by omega)).symm
  · unfold cell
    rw [Int.ediv_lt_iff_lt_mul (by omega)]
    push_cast
    rfl

theorem fold_zero (n : ℕ) : fold n (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [fold]

/-- Neighbors in different cells have the same image, a point of the outer layer. -/
theorem fold_eq_of_cell_ne (hn : 0 < n) (h : (grid d).Adj x y) (hc : cell n x ≠ cell n y) :
    fold n x = fold n y ∧ fold n x ∈ shell d n := by
  wlog hxy : ∃ i, y i = x i + 1 ∧ ∀ j, j ≠ i → x j = y j generalizing x y
  · obtain ⟨i, h1 | h1, h2⟩ := adj_iff.mp h
    · exact absurd ⟨i, h1, h2⟩ hxy
    · obtain ⟨h3, h4⟩ := this h.symm hc.symm ⟨i, h1, fun j hj ↦ (h2 j hj).symm⟩
      exact ⟨h3.symm, h3 ▸ h4⟩
  obtain ⟨i, hi, hj⟩ := hxy
  have hn' : (0 : ℤ) < n := by omega
  have hci : x i / n ≠ y i / n := by
    refine fun h' ↦ hc (funext fun j ↦ ?_)
    by_cases hij : j = i
    · rw [hij]
      exact h'
    · simp only [cell, hj j hij]
  have h1 := Int.mul_ediv_add_emod (x i) n
  have h2 := Int.mul_ediv_add_emod (y i) n
  have h3 := Int.emod_nonneg (x i) hn'.ne'
  have h4 := Int.emod_lt_of_pos (x i) hn'
  have h5 := Int.emod_nonneg (y i) hn'.ne'
  have h6 := Int.emod_lt_of_pos (y i) hn'
  have h7 : y i / n = x i / n + 1 := by
    have h8 : x i / n ≤ y i / n := Int.ediv_le_ediv hn' (by omega)
    have h9 : y i / n < x i / n + 2 := by
      by_contra h9
      have h10 : (n : ℤ) * (x i / n + 2) ≤ n * (y i / n) :=
        mul_le_mul_of_nonneg_left (not_lt.mp h9) hn'.le
      linarith
    omega
  rw [h7, mul_add, mul_one] at h2
  have h8 : x i % n = n - 1 := by omega
  have h9 : y i % n = 0 := by omega
  have h10 : fold n x i = 0 ∨ fold n x i = n - 1 := by
    unfold fold
    split_ifs <;> omega
  refine ⟨funext fun j ↦ ?_, fold_mem hn x, i, h10⟩
  by_cases hij : j = i
  · rw [hij]
    unfold fold
    rw [h7, h8, h9]
    by_cases he : Even (x i / (n : ℤ)) <;> simp [he]
  · simp only [fold, hj j hij]

end StatMech.CutCount.FoldMap
