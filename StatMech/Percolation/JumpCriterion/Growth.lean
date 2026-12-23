module

public import StatMech.Percolation.JumpCriterion.Recursion
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The lower limit of `Φ(N) / log N`

`lowerGrowth J` is the constant `C₋` of a kernel `J`, with values in `[0, ∞]`. It is linear in `J`,
it is infinite exactly if `Φ(N) / log N → ∞`, and it equals `B` if `d² J d → B`.
-/
@[expose] public section
noncomputable section
open NNReal ENNReal Finset Filter Topology Asymptotics
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

/-- `C₋`, the lower limit of `Φ(N) / log N`, with values in `[0, ∞]`. -/
def lowerGrowth (J : ℕ → ℝ≥0) : ℝ≥0∞ :=
  liminf (fun N : ℕ ↦ ENNReal.ofReal (crossing J N / Real.log N)) atTop

theorem crossing_smul (J : ℕ → ℝ≥0) (β : ℝ≥0) (N : ℕ) :
    crossing (β • J) N = β * crossing J N := by
  rw [crossing, crossing, ← _root_.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

/-- `C₋` is linear in the couplings. -/
theorem lowerGrowth_smul (J : ℕ → ℝ≥0) (β : ℝ≥0) :
    lowerGrowth (β • J) = β * lowerGrowth J := by
  rw [lowerGrowth, lowerGrowth, ← ENNReal.liminf_const_mul_of_ne_top coe_ne_top]
  refine congrArg (liminf · atTop) (funext fun N ↦ ?_)
  rw [crossing_smul, mul_div_assoc, ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- `C₋` is infinite exactly if `Φ(N) / log N` tends to infinity. -/
theorem lowerGrowth_eq_top_iff :
    lowerGrowth J = ⊤ ↔ Tendsto (fun N : ℕ ↦ crossing J N / Real.log N) atTop atTop := by
  refine ⟨fun h ↦ tendsto_atTop.mpr fun b ↦ ?_, fun h ↦
    (ENNReal.tendsto_ofReal_atTop.comp h).liminf_eq⟩
  have hb : ENNReal.ofReal b < lowerGrowth J := h ▸ ofReal_lt_top
  filter_upwards [eventually_lt_of_lt_liminf hb] with N hN
  exact le_of_not_ge fun h ↦ hN.not_ge (ENNReal.ofReal_le_ofReal h)

/-- If `C₋ < c`, then `Φ(N) ≤ c log N` for infinitely many `N`. -/
theorem frequently_of_lowerGrowth_lt {c : ℝ} (h : lowerGrowth J < ENNReal.ofReal c) :
    ∃ᶠ N : ℕ in atTop, crossing J N ≤ c * Real.log N := by
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) h).and_eventually
    (eventually_ge_atTop 2)).mono fun N ⟨hN, hN₂⟩ ↦ ?_
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN₂)
  rw [← div_le_iff₀ hlog]
  exact le_of_not_ge fun h ↦ hN.not_ge (ENNReal.ofReal_le_ofReal h)

/-- The pairs longer than `N` contribute a bounded amount to `Φ(N)` if `d² J d` is bounded. -/
theorem crossing_sub_sum_le (hJ : Summable J) {C : ℝ}
    (hC : ∀ d : ℕ, (J (d + 1) : ℝ) ≤ C * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) {N : ℕ} (hN : 0 < N) :
    crossing J N - ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * J (d + 1) ∈ Set.Icc 0 C := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC₀ : 0 ≤ C := by simpa using (NNReal.coe_nonneg (J 1)).trans (hC 0)
  have h := (summable_min hJ N).sum_add_tsum_nat_add N
  have h₁ : ∑ d ∈ range N, (min (d + 1) N : ℕ) * (J (d + 1) : ℝ) =
      ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * J (d + 1) :=
    sum_congr rfl fun d hd ↦ by rw [min_eq_left (mem_range.mp hd)]
  rw [h₁] at h
  rw [crossing, ← h, add_sub_cancel_left]
  have h₀ (d : ℕ) : (0 : ℝ) ≤ (min (d + N + 1) N : ℕ) * (J (d + N + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨tsum_nonneg h₀, Real.tsum_le_of_sum_range_le h₀ fun M ↦ ?_⟩
  calc _ ≤ ∑ d ∈ range M, N * C * (1 / ((N : ℝ) + 1 + d) ^ 2) := sum_le_sum fun d _ ↦ by
        rw [min_eq_right (by omega), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hC (d + N)).trans_eq ?_) hN'.le
        push_cast
        rw [one_div]
        congr 3
        ring
    _ ≤ N * C * (1 / N) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Lower.sum_inv_sq_le hN' M) (by positivity)
    _ = C := by field_simp

/-- If `d² J d` converges to `B`, then `Φ(N) / log N` converges to `B`. -/
theorem tendsto_crossing_div_log {B : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    Tendsto (fun N : ℕ ↦ crossing J N / Real.log N) atTop (𝓝 B) := by
  obtain ⟨C, -, hC⟩ := ScaleChoice.exists_inverse_square_bound hlim
  have hJ : Summable J := by
    refine (NNReal.summable_nat_add_iff 1).mp (NNReal.summable_coe.mp ?_)
    refine Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) hC (Summable.mul_left C ?_)
    exact (summable_nat_add_iff (f := fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) 1).mpr
      (_root_.Real.summable_nat_pow_inv.mpr one_lt_two)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- harmonic numbers
  let g : ℕ → ℝ := fun d ↦ ((d + 1 : ℕ) : ℝ)⁻¹
  let H : ℕ → ℝ := fun N ↦ ∑ d ∈ range N, g d
  have hH (N : ℕ) : H N = harmonic N := by simp [H, g, harmonic]
  have hHlog : Tendsto (fun N : ℕ ↦ H N / Real.log N) atTop (𝓝 1) := by
    have h := (Real.tendsto_harmonic_sub_log.div_atTop hlog).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with N hN
    rw [hH]
    field_simp
    ring
  have hHtop : Tendsto H atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) (hlog.comp (tendsto_add_atTop_nat 1))
    rw [hH]
    exact log_add_one_le_harmonic N
  -- the partial sums
  let f : ℕ → ℝ := fun d ↦ ((d + 1 : ℕ) : ℝ) * J (d + 1) - B * g d
  have hf : f =o[atTop] g := by
    have h₁ : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ 2 * J (d + 1) - B) atTop (𝓝 0) := by
      simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub_const B
    have h₂ := ((isLittleO_one_iff ℝ).mpr h₁).mul_isBigO (isBigO_refl g atTop)
    refine h₂.congr (fun d ↦ ?_) fun d ↦ one_mul _
    simp only [f, g]
    field_simp
  have hsum : Tendsto (fun N ↦ (∑ d ∈ range N, f d) / H N) atTop (𝓝 0) :=
    (hf.sum_range (fun d ↦ by positivity) hHtop).tendsto_div_nhds_zero
  -- the long pairs
  have hlong : Tendsto (fun N : ℕ ↦ (crossing J N -
      ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * J (d + 1)) / Real.log N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hlog.const_div_atTop C) ?_ ?_ <;>
    filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with N hN hN₀
    · exact div_nonneg (crossing_sub_sum_le hJ hC hN₀).1 hN.le
    · exact div_le_div_of_nonneg_right (crossing_sub_sum_le hJ hC hN₀).2 hN.le
  have h := ((hsum.mul hHlog).add (hHlog.const_mul B)).add hlong
  rw [zero_mul, mul_one, zero_add, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0, hHtop.eventually_gt_atTop 0] with N hN hN₁
  have h₁ : ∑ d ∈ range N, f d = ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * J (d + 1) - B * H N := by
    simp only [f, H, sum_sub_distrib, mul_sum]
  rw [h₁]
  field_simp
  ring

/-- If `d² J d` converges to `B`, then `C₋ = B`. -/
theorem lowerGrowth_eq_of_tendsto {B : ℝ}
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    lowerGrowth J = ENNReal.ofReal B :=
  (ENNReal.tendsto_ofReal (tendsto_crossing_div_log hlim)).liminf_eq

end StatMech.Excess
