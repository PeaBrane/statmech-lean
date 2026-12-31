module

public import StatMech.Percolation.Excess

/-!
# The choice of scales

If `d² K d` converges, the deficit at `2 ^ k` grows at most linearly in `k`. So after subtraction of
a linear function it has infinitely many running minima. Along these scales `N` the deficit at `N`
exceeds that at `2 ^ (-j) N` by at most a constant times `j`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K : ℕ → ℝ≥0}

/-- Along the scales `2 ^ k s` the deficit exceeds that at `2 ^ (k s - j)` by at most `c j`. -/
def RunningMinima (K : ℕ → ℝ≥0) (c : ℝ) (k : ℕ → ℕ) : Prop :=
  ∀ s j, j ≤ k s → deficit K (2 ^ k s) - deficit K (2 ^ (k s - j)) ≤ c * j

namespace ScaleChoice

/-- The inverse squares beyond `N`. -/
def tail (N d : ℕ) : ℝ := if N ≤ d then (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0

theorem tail_nonneg (N d : ℕ) : 0 ≤ tail N d := by
  unfold tail
  split_ifs <;> positivity

theorem sum_tail_le {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ d ∈ range M, tail N d ≤ (N : ℝ)⁻¹ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h (j : ℕ) : ∑ d ∈ range (N + j), tail N d ≤ (N : ℝ)⁻¹ - ((N + j : ℕ) : ℝ)⁻¹ := by
    induction j with
    | zero =>
      rw [add_zero, sub_self]
      exact (sum_eq_zero fun d hd ↦ ite_eq_right (not_le.mpr (mem_range.mp hd))).le
    | succ j ih =>
      rw [← add_assoc, sum_range_succ, tail, ite_eq_left (Nat.le_add_right N j)]
      have hx : (0 : ℝ) < (N + j : ℕ) := Nat.cast_pos.mpr (by omega)
      have : (((N + j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((N + j : ℕ) : ℝ)⁻¹ - ((N + j + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Nat.cast_add _ 1, Nat.cast_one]
        set x := ((N + j : ℕ) : ℝ)
        rw [inv_sub_inv hx.ne' (by positivity), add_sub_cancel_left, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left M N)) fun _ _ _ ↦
    tail_nonneg _ _).trans ((h M).trans (sub_le_self _ (by positivity)))

theorem summable_tail {N : ℕ} (hN : 0 < N) : Summable (tail N) :=
  summable_of_sum_range_le (tail_nonneg N) (sum_tail_le hN)

theorem tsum_tail_le {N : ℕ} (hN : 0 < N) : ∑' d, tail N d ≤ (N : ℝ)⁻¹ :=
  Real.tsum_le_of_sum_range_le (tail_nonneg N) (sum_tail_le hN)

/-- A convergent sequence `d² K d` is bounded. -/
theorem exists_inverse_square_bound {β : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (K (d + 1) : ℝ) ≤ C * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun d ↦ ?_⟩
  have h := (hC (Set.mem_range_self (d + 1))).trans (le_max_left C 1)
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

/-- The bound for the deficit in `deficit_le`. -/
def crossing (K : ℕ → ℝ≥0) (N : ℕ) : ℝ := ∑' d, (min (d + 1) N : ℕ) * (K (d + 1) : ℝ)

theorem crossing_smul (J : ℕ → ℝ≥0) (β : ℝ≥0) (N : ℕ) :
    crossing (β • J) N = β * crossing J N := by
  rw [crossing, crossing, ← _root_.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem crossing_double (hK : Summable K) {C : ℝ}
    (hC : ∀ d : ℕ, (K (d + 1) : ℝ) ≤ C * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) {N : ℕ} (hN : 0 < N) :
    crossing K (2 * N) ≤ crossing K N + C := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs := (summable_tail hN).mul_left (N * C)
  have hterm (d : ℕ) : (min (d + 1) (2 * N) : ℕ) * (K (d + 1) : ℝ) ≤
      (min (d + 1) N : ℕ) * (K (d + 1) : ℝ) + N * C * tail N d := by
    unfold tail
    split_ifs with h
    · have h₁ : min (d + 1) (2 * N) ≤ min (d + 1) N + N := by omega
      have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h₁)
        (NNReal.coe_nonneg (K (d + 1)))
      rw [Nat.cast_add, add_mul] at h₂
      have h₃ := mul_le_mul_of_nonneg_left (hC d) hN'.le
      linarith
    · rw [min_eq_left (by omega : d + 1 ≤ 2 * N), min_eq_left (by omega : d + 1 ≤ N), mul_zero,
        add_zero]
  have hC₀ : 0 ≤ C := by
    have h₀ := (NNReal.coe_nonneg (K 1)).trans (hC 0)
    simpa using h₀
  refine ((summable_min hK (2 * N)).tsum_le_tsum hterm ((summable_min hK N).add hs)).trans ?_
  rw [(summable_min hK N).tsum_add hs, (summable_tail hN).tsum_mul_left (N * C)]
  refine add_le_add_right ?_ _
  have := mul_le_mul_of_nonneg_left (tsum_tail_le hN) (by positivity : 0 ≤ N * C)
  refine this.trans_eq ?_
  field_simp

end ScaleChoice

open ScaleChoice

/-- If `d² K d` converges, there are scales `2 ^ k s → ∞` along which the deficit has running
minima, up to a linear function. -/
theorem exists_runningMinima (hK : Summable K) {β : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) :
    ∃ (c : ℝ) (k : ℕ → ℕ), 0 < c ∧ StrictMono k ∧ RunningMinima K c k := by
  obtain ⟨C, hC₀, hC⟩ := exists_inverse_square_bound hlim
  have hgrow (k : ℕ) : crossing K (2 ^ k) ≤ crossing K 1 + C * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := crossing_double hK hC (N := 2 ^ k) (by positivity)
      rw [pow_succ']
      push_cast
      linarith
  have hbot : Tendsto (fun k : ℕ ↦ deficit K (2 ^ k) - (C + 1) * k) atTop atBot := by
    refine tendsto_atBot_mono (f := fun k : ℕ ↦ crossing K 1 + -(k : ℝ)) (fun k ↦ ?_)
      (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have h₁ : deficit K (2 ^ k) ≤ crossing K (2 ^ k) := deficit_le hK (2 ^ k)
    have h₂ := hgrow k
    linarith
  obtain ⟨k, hk, hmin⟩ := extraction_of_frequently_atTop (frequently_low_scores hbot)
  refine ⟨C + 1, k, by positivity, hk, fun s j hj ↦ ?_⟩
  rcases j.eq_zero_or_pos with rfl | hj₀
  · simp
  have := hmin s (k s - j) (by omega)
  rw [Nat.cast_sub hj] at this
  linarith

end StatMech.Excess
