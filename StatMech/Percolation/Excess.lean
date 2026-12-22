module

public import StatMech.Percolation.Excess.Connect
public import StatMech.Percolation.Excess.Deletion

/-!
# The excess per vertex of long-range percolation on the line

For a summable kernel `K`, `intervalExcess K N` is the mean excess (edges minus vertices plus
components) of the Poisson multigraph with rates `K |i - l|` on an interval with `N` points. This
file and the files it imports prove the following.

* The increments of `intervalExcess K` increase to a limit `density K`, which is also the limit of
  `intervalExcess K N / N`: `increment_monotone`, `increment_mem_Icc`, `tendsto_increment`,
  `tendsto_intervalExcess_div` in `Excess.Density`.
* The deficit `N * density K - intervalExcess K N` is nonnegative, increasing and bounded by the
  rates that leave an interval: `deficit_nonneg`, `deficit_monotone`, `deficit_le`.
* The response to added rates is an integral of connection probabilities, inside an interval
  (`intervalExcess_add_sub` in `Excess.Density`) and on the line (`density_add_sub`).
* Deleting a small total rate `ℓ` lowers the density by at least `(θ² - ε) ℓ`:
  `deletion_response`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K H D : ℕ → ℝ≥0}

/-! ### The deficit of an interval -/

/-- For a summable kernel `c_K` increases with `N`. -/
theorem deficit_monotone (hK : Summable K) : Monotone (deficit K) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have h : intervalExcess K (N + 1) - intervalExcess K N ≤ density K :=
    le_ciSup (bddAbove_increment hK) N
  unfold deficit
  push_cast
  linarith

/-- For a summable kernel `c_K(N) = N p_K - q_K(N)` is nonnegative. -/
theorem deficit_nonneg (hK : Summable K) (N : ℕ) : 0 ≤ deficit K N :=
  deficit_zero K ▸ deficit_monotone hK N.zero_le

/-- For a summable kernel `c_K(N)` is at most `∑_{d ≥ 1} min(d, N) K d`. -/
theorem deficit_le (hK : Summable K) (N : ℕ) :
    deficit K N ≤ ∑' d, (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  set B := ∑' d, (min (d + 1) N : ℕ) * (K (d + 1) : ℝ)
  have hk (k : ℕ) : intervalExcess K (k * N) ≤ k * (intervalExcess K N + B) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := intervalExcess_add_le hK (k * N) N
      rw [Nat.succ_mul]
      push_cast
      linarith
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht := ((tendsto_intervalExcess_div hK).comp
    (tendsto_id.atTop_mul_const' hN)).const_mul (N : ℝ)
  have hle : N * density K ≤ intervalExcess K N + B := by
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨1, fun k hk₁ ↦ ?_⟩)
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk₁
    have := hk k
    simp only [Function.comp_apply, id]
    rw [Nat.cast_mul, mul_div_assoc', mul_comm (k : ℝ), mul_div_mul_left _ _ hN'.ne',
      div_le_iff₀ hk']
    linarith
  unfold deficit
  linarith

/-! ### Response to added or deleted rates -/

/-- For every kernel `K`, deleting a kernel `D ≤ K` does not raise the expected excess of an
interval, and lowers it by at most `∑_{i<l} D (l - i) P_K(i ↔ l)`, with connections inside the
interval at the rates before the deletion. -/
theorem intervalExcess_sub_mem_Icc (hD : D ≤ K) (N : ℕ) :
    intervalExcess K N - intervalExcess (K - D) N ∈ Set.Icc 0
      (∑ e : IntervalEdge N, (rate D N e : ℝ) *
        linkProb (interval N) (rate K N) e.1.1 e.1.2) := by
  have h := meanExcess_add_sub_mem_Icc (interval N) (rate (K - D) N) (rate D N)
  have hK : rate (K - D) N + rate D N = rate K N :=
    funext fun e ↦ tsub_add_cancel_of_le (hD (separation e))
  rwa [hK] at h

/-- For summable kernels `H` and `D`, the density rises by the integral over `s` of `∑_{d ≥ 1} D d
P(0 ↔ d)`, with probabilities on the whole line at the rates `H + s D`. -/
theorem density_add_sub (hH : Summable H) (hD : Summable D) :
    density (H + D) - density H =
      ∫ s in (0 : ℝ)..1, ∑' d, (D (d + 1) : ℝ) *
        lineLinkProb (H + s.toNNReal • D) (d + 1) := by
  refine tendsto_nhds_unique ((tendsto_intervalExcess_div (hH.add hD)).sub
    (tendsto_intervalExcess_div hH)) ?_
  have hF (N : ℕ) : intervalExcess (H + D) N / N - intervalExcess H N / N =
      ∫ s in (0 : ℝ)..1, linkAverage (H + s.toNNReal • D) D N := by
    rw [← _root_.sub_div, intervalExcess_add_sub, ← intervalIntegral.integral_div]
    rfl
  refine Tendsto.congr (fun N ↦ (hF N).symm) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ∑' d, (D (d + 1) : ℝ)) (.of_forall fun N ↦ ?_) (.of_forall fun N ↦ .of_forall
      fun s _ ↦ ?_) intervalIntegrable_const (.of_forall fun s _ ↦ tendsto_linkAverage _ hD)
  · -- On `[0, 1]` the average is a finite sum of continuous functions of `s`.
    have hc : Continuous fun s ↦ (∑ e : IntervalEdge N, (rate D N e : ℝ) *
        linkLine (interval N) (fun e ↦ rate H N e) (fun e ↦ rate D N e) e s) / N :=
      (continuous_finsetSum _ fun e _ ↦
        continuous_const.mul (continuous_linkLine _ _ _ e)).div_const _
    refine hc.aestronglyMeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine .of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    unfold linkAverage
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [linkLine_eq (interval N) (rate H N) (rate D N) e hs.1.le]
    rfl
  · have h := linkAverage_mem_Icc (K := H + s.toNNReal • D) hD N
    rw [Real.norm_of_nonneg h.1]
    exact h.2

/-! ### Small deletions -/

/-- Response to a small deletion, uniformly over deletions. Let `K` be summable. For every `ε > 0`
there is `δ > 0` such that deleting any kernel `D ≤ K` of total rate `ℓ = ∑_{d ≥ 1} D d ≤ δ`
lowers the excess per vertex by at least `(θ_K² - ε) ℓ`, where `θ_K` is the density of the
infinite cluster before the deletion.
-/
theorem deletion_response (hK : Summable K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℕ → ℝ≥0, D ≤ K → ∑' d, (D (d + 1) : ℝ) ≤ δ →
      (theta K ^ 2 - ε) * ∑' d, (D (d + 1) : ℝ) ≤ density K - density (K - D) := by
  set A := Real.exp (1 / (ε / 8)) + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (Real.exp_pos _).le
  have hη : 0 < ε / (16 * A) := by positivity
  obtain ⟨M, hM⟩ := ((tendsto_large K).eventually_lt_const (lt_add_of_pos_right _ hη)).exists
  refine ⟨ε / (24 * A * (M + 1)), by positivity, fun D hDK hl ↦ ?_⟩
  have hD : Summable D := NNReal.summable_of_le hDK hK
  have hH : Summable (K - D) := NNReal.summable_of_le (fun d ↦ tsub_le_self) hK
  have hKD : K - D + D = K := funext fun d ↦ tsub_add_cancel_of_le (hDK d)
  have hl₀ : 0 ≤ ∑' d, (D (d + 1) : ℝ) := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  rcases hl₀.eq_or_lt with h₀ | h₀
  · rw [← h₀, mul_zero, sub_nonneg]
    exact (density_le_add hH hD).trans_eq (by rw [hKD])
  have key := deletion_explicit hH hD (ε := ε / 8) (η := ε / (16 * A)) (by positivity) M
    (by rw [hKD]; exact hM.le) h₀
  rw [hKD] at key
  set l := ∑' d, (D (d + 1) : ℝ)
  refine le_trans ?_ key
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hl₀
  have h₁ : A * (ε / (16 * A)) = ε / 16 := by field_simp
  have h₂ : A * (l * M) ≤ ε / 24 := by
    have hM₀ : (0 : ℝ) ≤ M := M.cast_nonneg
    have h := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ A * (M + 1))
    have h' : A * (M + 1) * (ε / (24 * A * (M + 1))) = ε / 24 := by field_simp
    nlinarith [mul_nonneg (zero_le_one.trans hA) hl₀]
  have h₃ : ε / (16 * A) ≤ ε / 16 := by
    rw [← h₁]
    exact le_mul_of_one_le_left hη.le hA
  have h₄ : l * M ≤ ε / 24 :=
    (le_mul_of_one_le_left (mul_nonneg hl₀ M.cast_nonneg) hA).trans h₂
  change 2 * (ε / (16 * A) + 2 * l * M + ε / 8 + A * (ε / (16 * A) + 4 * l * M)) ≤ ε
  have h₅ : A * (ε / (16 * A) + 4 * l * M) = A * (ε / (16 * A)) + 4 * (A * (l * M)) := by ring
  rw [h₅, h₁]
  linarith

end StatMech.Excess
