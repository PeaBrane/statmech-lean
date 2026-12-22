module

public import StatMech.Percolation.Excess.Interval
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The excess per vertex

The increments `q_K(N + 1) - q_K(N)` of the mean excess of an interval increase to a limit
`density K`, and the deficit `N p_K - q_K(N)` is bounded by the rates that leave an interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K H D : ℕ → ℝ≥0}

theorem summable_shift (hK : Summable K) : Summable fun d ↦ (K (d + 1) : ℝ) :=
  (_root_.summable_nat_add_iff (f := fun d ↦ (K d : ℝ)) 1).mpr (NNReal.summable_coe.mpr hK)

theorem reach_le (hK : Summable K) (N : ℕ) : reach K N ≤ ∑' d, (K (d + 1) : ℝ) :=
  (summable_shift hK).sum_le_tsum _ fun _ _ ↦ NNReal.coe_nonneg _

theorem tendsto_reach (hK : Summable K) :
    Tendsto (reach K) atTop (𝓝 (∑' d, (K (d + 1) : ℝ))) :=
  (summable_shift hK).hasSum.tendsto_sum_nat

@[simp] theorem intervalExcess_zero (K : ℕ → ℝ≥0) : intervalExcess K 0 = 0 := by
  have h₁ := meanClusters_le K 0
  have h₂ := meanClusters_nonneg K 0
  rw [intervalExcess_eq]
  simp only [range_zero, sum_empty, Nat.cast_zero] at h₁ ⊢
  linarith

theorem intervalExcess_nonneg (K : ℕ → ℝ≥0) (N : ℕ) : 0 ≤ intervalExcess K N :=
  meanExcess_nonneg _ _

/-- One more point adds its edges into the interval and at most one cluster. -/
theorem increment_eq (K : ℕ → ℝ≥0) (N : ℕ) : intervalExcess K (N + 1) - intervalExcess K N =
    reach K N - 1 + (meanClusters K (N + 1) - meanClusters K N) := by
  rw [intervalExcess_eq, intervalExcess_eq, sum_range_succ]
  push_cast
  ring

/-- For every kernel, the increments `q_K(N + 1) - q_K(N)` increase with `N`. -/
theorem increment_monotone (K : ℕ → ℝ≥0) :
    Monotone fun N ↦ intervalExcess K (N + 1) - intervalExcess K N := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have h := meanClusters_convex K N
  have hr : reach K (N + 1) = reach K N + K (N + 1) := sum_range_succ _ _
  rw [increment_eq, increment_eq, hr]
  linarith

/-- For a summable kernel the increments lie between `0` and the total rate `∑_{d ≥ 1} K d`. -/
theorem increment_mem_Icc (hK : Summable K) (N : ℕ) :
    intervalExcess K (N + 1) - intervalExcess K N ∈ Set.Icc 0 (∑' d, (K (d + 1) : ℝ)) := by
  constructor
  · refine le_trans ?_ (increment_monotone K N.zero_le)
    change 0 ≤ intervalExcess K 1 - intervalExcess K 0
    rw [intervalExcess_zero, sub_zero]
    exact intervalExcess_nonneg K _
  · have h₁ := meanClusters_add_le K N 1
    have h₂ := meanClusters_le K 1
    have h₃ := reach_le hK N
    rw [increment_eq]
    push_cast at h₂
    linarith

theorem bddAbove_increment (hK : Summable K) :
    BddAbove (Set.range fun N ↦ intervalExcess K (N + 1) - intervalExcess K N) :=
  ⟨_, Set.forall_mem_range.mpr fun N ↦ (increment_mem_Icc hK N).2⟩

/-- For a summable kernel the increments converge to the density `p_K`. -/
theorem tendsto_increment (hK : Summable K) :
    Tendsto (fun N ↦ intervalExcess K (N + 1) - intervalExcess K N) atTop (𝓝 (density K)) :=
  tendsto_atTop_ciSup (increment_monotone K) (bddAbove_increment hK)

/-- For a summable kernel `q_K(N) / N` converges to `p_K`. -/
theorem tendsto_intervalExcess_div (hK : Summable K) :
    Tendsto (fun N : ℕ ↦ intervalExcess K N / N) atTop (𝓝 (density K)) := by
  refine (tendsto_increment hK).cesaro.congr fun N ↦ ?_
  rw [sum_range_sub, intervalExcess_zero, sub_zero, inv_mul_eq_div]

@[simp] theorem deficit_zero (K : ℕ → ℝ≥0) : deficit K 0 = 0 := by simp [deficit]

theorem summable_min (hK : Summable K) (N : ℕ) :
    Summable fun d ↦ (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) :=
  ((summable_shift hK).mul_left (N : ℝ)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)) fun _ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (NNReal.coe_nonneg _)

/-- The rates between two neighboring intervals, the second one of length `N`. -/
theorem across_le (hK : Summable K) (M N : ℕ) :
    ∑ l ∈ range (M + N), reach K l - ∑ l ∈ range M, reach K l - ∑ l ∈ range N, reach K l ≤
      ∑' d, (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) := by
  have hs (j : ℕ) : Summable fun d ↦ if j ≤ d then (K (d + 1) : ℝ) else 0 :=
    (summable_shift hK).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> simp) fun _ ↦ by split_ifs <;> simp
  have hj (j : ℕ) : reach K (M + j) - reach K j ≤ ∑' d, if j ≤ d then (K (d + 1) : ℝ) else 0 := by
    refine le_trans (le_of_eq ?_) ((hs j).sum_le_tsum (range (j + M)) fun d _ ↦ by
      split_ifs <;> simp)
    rw [add_comm M j, reach, reach, sum_range_add, add_sub_cancel_left, sum_range_add,
      sum_eq_zero fun d hd ↦ ite_eq_right (not_le.mpr (mem_range.mp hd)), zero_add]
    exact sum_congr rfl fun d _ ↦ (ite_eq_left (Nat.le_add_right j d)).symm
  have hd (d : ℕ) : ∑ j ∈ range N, (if j ≤ d then (K (d + 1) : ℝ) else 0) =
      (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) := by
    have : (range N).filter (· ≤ d) = range (min (d + 1) N) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, this, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_add, add_sub_cancel_left, ← sum_sub_distrib]
  refine (sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_)
  rw [← Summable.tsum_finsetSum fun j _ ↦ hs j]
  exact tsum_congr hd

/-- The mean excess is subadditive up to the rates that leave an interval. -/
theorem intervalExcess_add_le (hK : Summable K) (M N : ℕ) : intervalExcess K (M + N) ≤
    intervalExcess K M + intervalExcess K N + ∑' d, (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) := by
  have h₁ := across_le hK M N
  have h₂ := meanClusters_add_le K M N
  rw [intervalExcess_eq, intervalExcess_eq, intervalExcess_eq]
  push_cast at h₁ ⊢
  linarith

/-! ### Two kernels -/

theorem rate_add_smul (H D : ℕ → ℝ≥0) (s : ℝ≥0) (N : ℕ) :
    rate (H + s • D) N = rate H N + s • rate D N := rfl

/-- For all kernels `H` and `D`, raising the rates from `H` to `H + D` raises the expected excess
by the integral over `s` of `∑_{i<l} D (l - i) P(i ↔ l)` at the rates `H + s D`. -/
theorem intervalExcess_add_sub (H D : ℕ → ℝ≥0) (N : ℕ) :
    intervalExcess (H + D) N - intervalExcess H N =
      ∫ s in (0 : ℝ)..1, ∑ e : IntervalEdge N, (rate D N e : ℝ) *
        linkProb (interval N) (rate (H + s.toNNReal • D) N) e.1.1 e.1.2 :=
  meanExcess_add_sub (interval N) (rate H N) (rate D N)

/-- The density does not decrease when rates are added. -/
theorem density_le_add (hH : Summable H) (hD : Summable D) : density H ≤ density (H + D) := by
  refine le_of_tendsto_of_tendsto' (tendsto_intervalExcess_div hH)
    (tendsto_intervalExcess_div (hH.add hD)) fun N ↦ div_le_div_of_nonneg_right ?_ N.cast_nonneg
  have := (meanExcess_add_sub_mem_Icc (interval N) (rate H N) (rate D N)).1
  exact sub_nonneg.mp this

end StatMech.Excess
