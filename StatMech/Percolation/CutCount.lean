module

public import StatMech.Percolation.CutCount.CutCard
public import StatMech.Percolation.CutCount.LatticeBound
public import StatMech.Percolation.CutCount.TreeEntropy

/-!
# Minimal cuts and spanning trees of `ℤ^d`

Let `h_d` be the integral of `log (2 d - 2 ∑ cos (2 π x_i))` over the unit cube and
`κ_d = h_d / (d - 1)`, `d ≥ 2`.

* `tendsto_log_treeCount_cube`: the cube `{0, …, n - 1}^d` has `exp (h_d n^d + o(n^d))` spanning
  trees.
* `treeBound_slope`: a finite connected subgraph of `ℤ^d` with `b` independent cycles has at least
  `exp (κ_d b)` spanning trees. `TreeBound.le_slope`: no larger constant works.
* `sum_cuts_le`: the finite minimal cuts `C` through an edge satisfy `∑ exp (-κ_d (|C| - 1)) ≤ 1/d`.
  So at most `exp (κ_d (m - 1)) / d` of them have `m` edges (`card_cuts_le`).

The number of spanning trees is the squared covolume of the lattice of integral cycles. Its
logarithm minus `κ_d` times the dimension is submodular in the space of cycles. If it were negative
for some space, then a minimal such space and its images under translations and permutations of the
coordinates would span a symmetric space with a very negative value. Symmetric spaces have a lower
bound that excludes this. The cut count follows by cutting sets out of many disjoint cubes.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount

variable {d : ℕ}

/-- **The spanning tree inequality.** Every finite connected subgraph of `ℤ^d`, `d ≥ 2`, with `b`
independent cycles has at least `exp (κ_d b)` spanning trees. -/
theorem treeBound_slope (hd : 2 ≤ d) : TreeBound d (slope d) :=
  treeBound_slope_of hd (fun _ ↦ gram_cycleSpace) (fun _ ↦ finrank_cycleSpace)
    (fun _ ↦ span_cycleSpace) (tendsto_log_treeCount_cube (by omega))

/-- The constant in the spanning tree inequality is optimal. -/
theorem TreeBound.le_slope (hd : 2 ≤ d) {κ : ℝ} (h : TreeBound d κ) : κ ≤ slope d :=
  h.le_slope_of hd (tendsto_log_treeCount_cube (by omega))

theorem treeCount_cube_le (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (treeCount ((grid d).induce (cube d n)) : ℝ) ≤
      exp ((slope d * (d - 1) + ε) * (n : ℝ) ^ d) := by
  have hd' : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [slope, div_mul_cancel₀ _ hd']
  filter_upwards [(tendsto_log_treeCount_cube (by omega : 1 ≤ d)).eventually_lt_const
    (lt_add_of_pos_right _ hε), eventually_gt_atTop 0] with n hn h0
  rcases Nat.eq_zero_or_pos (treeCount ((grid d).induce (cube d n))) with h | h
  · rw [h, Nat.cast_zero]
    exact (exp_pos _).le
  · rw [← log_le_iff_le_exp (by exact_mod_cast h)]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le

/-- **The cut count.** For `d ≥ 2` and every edge `e` of `ℤ^d`, any finite family of finite minimal
cuts through `e` satisfies `∑ exp (-κ_d (|C| - 1)) ≤ 1 / d`. -/
theorem sum_cuts_le (hd : 2 ≤ d) {e : Sym2 (Fin d → ℤ)} (he : e ∈ (grid d).edgeSet)
    (F : Finset (Finset (Sym2 (Fin d → ℤ)))) (hF : ∀ C ∈ F, IsCut (grid d) C ∧ e ∈ C) :
    ∑ C ∈ F, exp (-(slope d * (#C - 1))) ≤ 1 / d :=
  sum_cuts_le_of_treeBound hd (treeBound_slope hd) (fun _ hε ↦ treeCount_cube_le hd hε) he F hF

/-- At most `exp (κ_d (m - 1)) / d` minimal cuts with `m` edges contain a given edge of `ℤ^d`, and
this is less than `(2 d) ^ (m / (d - 1))`. -/
theorem card_cuts_le (hd : 2 ≤ d) {e : Sym2 (Fin d → ℤ)} (he : e ∈ (grid d).edgeSet) (m : ℕ) :
    {C : Finset (Sym2 (Fin d → ℤ)) | IsCut (grid d) C ∧ e ∈ C ∧ #C = m}.Finite ∧
      ({C : Finset (Sym2 (Fin d → ℤ)) | IsCut (grid d) C ∧ e ∈ C ∧ #C = m}.ncard : ℝ) ≤
        exp (slope d * (m - 1)) / d ∧
      exp (slope d * (m - 1)) / d < (2 * d : ℝ) ^ ((m : ℝ) / (d - 1)) := by
  obtain ⟨h₁, h₂⟩ := card_cuts_le_of_sum (fun F hF ↦ sum_cuts_le hd he F hF) m
  have hd' : (0 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact ⟨h₁, h₂, exp_div_lt_rpow hd (CutSum.nonneg_of_treeBound hd (treeBound_slope hd)
    fun _ hε ↦ treeCount_cube_le hd hε)
    (div_le_div_of_nonneg_right (LatticeEntropy.entropy_le hd) hd') m⟩

end StatMech.CutCount
