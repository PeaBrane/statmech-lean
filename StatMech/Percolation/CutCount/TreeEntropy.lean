module

public import StatMech.Percolation.CutCount.TreeSpectrum
public import StatMech.Percolation.CutCount.TreeRiemann
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The spanning tree entropy of `ℤ^d`

The logarithm of the number of spanning trees of the cube `{0, …, n - 1}^d`, divided by `n ^ d`,
converges to the integral of `log (2 d - 2 ∑ cos (2 π x_i))` over the unit cube.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount
namespace TreeEntropy
open TreeSpectrum TreeRiemann

variable {d : ℕ}

theorem log_eigenvalue {n : ℕ} (j : Fin d → Fin n) :
    log (eigenvalue n j) = symbol fun i ↦ ((j i : ℕ) : ℝ) / n := by
  simp only [eigenvalue, symbol, mul_div_assoc]

theorem eigenvalue_pos {n : ℕ} [NeZero n] {j : Fin d → Fin n} (hj : j ≠ 0) :
    0 < eigenvalue n j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h0 : (0 : ℝ) < (j i : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
  have h1 : ((j i : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast (j i).2.le)
  have h2 := sq_le_two_sub_cos (by positivity) h1
  have h3 : 0 < (2 * (((j i : ℕ) : ℝ) / n)) ^ 2 := by positivity
  refine sum_pos' (fun k _ ↦ ?_) ⟨i, mem_univ i, by rw [mul_div_assoc]; exact h3.trans_le h2⟩
  linarith [cos_le_one (π * (j k : ℕ) / n)]

/-- The logarithm of the number of spanning trees of a cube is a Riemann sum up to `d log n`. -/
theorem log_treeCount_cube (n : ℕ) [NeZero n] :
    log (treeCount ((grid d).induce (cube d n))) =
      (∑ j : Fin d → Fin n, symbol fun i ↦ ((j i : ℕ) : ℝ) / n) - d * log n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpos (j : Fin d → Fin n) (hj : j ∈ ({0}ᶜ : Finset (Fin d → Fin n))) : eigenvalue n j ≠ 0 :=
    (eigenvalue_pos (by simpa using hj)).ne'
  have h := pow_mul_treeCount_cube (d := d) (n := n)
  have hτ : (treeCount ((grid d).induce (cube d n)) : ℝ) ≠ 0 :=
    right_ne_zero_of_mul (h ▸ prod_ne_zero_iff.mpr hpos)
  have h1 := congrArg log h
  rw [log_mul (pow_ne_zero _ hn) hτ, log_pow, log_prod hpos] at h1
  rw [Fintype.sum_eq_add_sum_compl 0, eq_sub_iff_add_eq, add_comm, h1]
  simp [symbol, log_eigenvalue]

theorem tendsto_log_div_pow (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ d * log n / (n : ℝ) ^ d) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := d) (by exact_mod_cast hd)).tendsto_div_nhds_zero
  have h1 := (h.comp tendsto_natCast_atTop_atTop).const_mul (d : ℝ)
  simpa [Function.comp_def, mul_div_assoc] using h1

end TreeEntropy

open TreeEntropy TreeRiemann

variable {d : ℕ}

/-- **Spanning trees of a cube.** The number of spanning trees of `{0, …, n - 1}^d` grows like
`exp (h_d n^d)`, where `h_d` is the integral of `log (2 d - 2 ∑ cos (2 π x_i))` over the unit
cube. -/
theorem tendsto_log_treeCount_cube (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ log (treeCount ((grid d).induce (cube d n))) / (n : ℝ) ^ d) atTop
      (𝓝 (entropy d)) := by
  have h := (tendsto_average hd).sub (tendsto_log_div_pow hd)
  rw [sub_zero] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have : NeZero n := ⟨by lia⟩
  simp only [log_treeCount_cube, sub_div]

end StatMech.CutCount
