module

public import StatMech.Percolation.CutCount.CutSum

/-!
# The number of minimal cuts with `m` edges

A bound for the sum of `exp (-κ (|C| - 1))` over all finite families of minimal cuts through an edge
bounds the number of those with `m` edges.
-/

@[expose] public section
noncomputable section
open Finset Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount

variable {d : ℕ}

/-- **The number of cuts with `m` edges, from the cut count.** If every finite family of finite
minimal cuts `C` through `e` satisfies `∑ exp (-κ (|C| - 1)) ≤ 1 / d`, then finitely many of these
cuts have `m` edges, at most `exp (κ (m - 1)) / d`. -/
theorem card_cuts_le_of_sum {κ : ℝ} {e : Sym2 (Fin d → ℤ)}
    (h : ∀ F : Finset (Finset (Sym2 (Fin d → ℤ))), (∀ C ∈ F, IsCut (grid d) C ∧ e ∈ C) →
      ∑ C ∈ F, exp (-(κ * (#C - 1))) ≤ 1 / d) (m : ℕ) :
    {C : Finset (Sym2 (Fin d → ℤ)) | IsCut (grid d) C ∧ e ∈ C ∧ #C = m}.Finite ∧
      ({C : Finset (Sym2 (Fin d → ℤ)) | IsCut (grid d) C ∧ e ∈ C ∧ #C = m}.ncard : ℝ) ≤
        exp (κ * (m - 1)) / d := by
  set S := {C : Finset (Sym2 (Fin d → ℤ)) | IsCut (grid d) C ∧ e ∈ C ∧ #C = m}
  have hle (F : Finset (Finset (Sym2 (Fin d → ℤ)))) (hF : (F : Set _) ⊆ S) :
      (#F : ℝ) ≤ exp (κ * (m - 1)) / d := by
    have h1 := h F fun C hC ↦ ⟨(hF hC).1, (hF hC).2.1⟩
    rw [sum_congr rfl fun C hC ↦ by rw [(hF hC).2.2], sum_const, nsmul_eq_mul, exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h1
    rwa [div_eq_mul_one_div, mul_comm]
  have hfin : S.Finite := by
    by_contra hS
    obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hS (⌊exp (κ * (m - 1)) / d⌋₊ + 1)
    have h1 := hle F hF
    rw [hc] at h1
    push_cast at h1
    exact (Nat.lt_floor_add_one _).not_ge h1
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hle _ (by simp)

/-- For `0 ≤ κ ≤ log (2 d) / (d - 1)` the bound for the number of cuts with `m` edges is less than
`(2 d) ^ (m / (d - 1))`. -/
theorem exp_div_lt_rpow (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ log (2 * d) / (d - 1))
    (m : ℕ) : exp (κ * (m - 1)) / d < (2 * d : ℝ) ^ ((m : ℝ) / (d - 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : κ * (m - 1) ≤ log (2 * d) * (m / (d - 1)) := by
    calc κ * (m - 1) ≤ κ * m := by nlinarith
      _ ≤ log (2 * d) / (d - 1) * m := by gcongr
      _ = _ := by ring
  rw [rpow_def_of_pos (by positivity)]
  calc exp (κ * (m - 1)) / d < exp (κ * (m - 1)) := div_lt_self (exp_pos _) (by linarith)
    _ ≤ _ := exp_le_exp.mpr h1

end StatMech.CutCount
