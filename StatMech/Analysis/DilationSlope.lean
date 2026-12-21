module

public import StatMech.Analysis.DilationExponent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic slope from one dilation ratio

The dyadic ratio controls the logarithm at consecutive powers of two.
Monotonicity traps the logarithm at every intermediate radius.
-/

public section
open Filter Real Topology

namespace StatMech

/-- A positive doubling limit determines a logarithmic slope for an antitone profile. -/
theorem slope_of_ratio {p : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∀ᶠ r in atTop, 0 < p r)
    (hm : Antitone p) (hr : Tendsto (fun r ↦ p (2 * r) / p r) atTop (𝓝 a)) :
    ∃ α : ℝ, Tendsto (fun r ↦ -log (p r) / log r) atTop (𝓝 α) := by
  have htwo : (1 : ℝ) < 2 := one_lt_two
  have hlog := log_pos htwo
  have hpow := tendsto_pow_atTop_atTop_of_one_lt htwo
  let F : ℕ → ℝ := fun i ↦ log (p (2 ^ i))
  have hinc : Tendsto (fun i ↦ F (i + 1) - F i) atTop (𝓝 (log a)) := by
    refine ((hr.comp hpow).log ha.ne').congr' ?_
    filter_upwards [hpow.eventually hp, (hpow.comp (tendsto_add_atTop_nat 1)).eventually hp]
      with i h h'
    change 0 < p (2 ^ (i + 1)) at h'
    change log (p (2 * 2 ^ i) / p (2 ^ i)) = _
    rw [← pow_succ', log_div h'.ne' h.ne']
  have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hsum := hinc.cesaro
  simp only [Finset.sum_range_sub] at hsum
  have hlim : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * F i) atTop (𝓝 (log a)) := by
    simpa only [← mul_add, sub_add_cancel, zero_mul, add_zero] using hsum.add (hinv.mul_const (F 0))
  have hnext : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * F (i + 1)) atTop (𝓝 (log a)) := by
    simpa only [← mul_add, sub_add_cancel, zero_mul, zero_add] using (hinv.mul hinc).add hlim
  let n : ℝ → ℕ := fun r ↦ ⌊log r / log 2⌋₊
  have hx := tendsto_log_atTop.atTop_div_const hlog
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hscale : Tendsto (fun r ↦ (n r : ℝ) / (log r / log 2)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hx
  have rescale (g : ℕ → ℝ) (hg : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * g i) atTop (𝓝 (log a))) :
      Tendsto (fun r ↦ -g (n r) / log r) atTop (𝓝 (-log a / log 2)) := by
    have h := ((hg.comp hn).mul hscale).neg.div_const (log 2)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0), eventually_gt_atTop 1] with r hi hr'
    have hl := log_pos hr'
    change -(((n r : ℝ)⁻¹ * g (n r)) * ((n r : ℝ) / (log r / log 2))) / log 2 = _
    field_simp
  refine ⟨-log a / log 2, tendsto_of_tendsto_of_tendsto_of_le_of_le' (rescale F hlim)
    (rescale (fun i ↦ F (i + 1)) hnext) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 1, hp] with r hr' hp'
    have hle : (2 : ℝ) ^ n r ≤ r := by
      rw [← log_le_log_iff (by positivity) (zero_lt_one.trans hr'), log_pow]
      exact (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg (log_nonneg hr'.le) hlog.le))
    exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log hp' (hm hle))) (log_nonneg hr'.le)
  · filter_upwards [eventually_gt_atTop 1,
      (hpow.comp ((tendsto_add_atTop_nat 1).comp hn)).eventually hp] with r hr' hp'
    have hle : r ≤ (2 : ℝ) ^ (n r + 1) := by
      rw [← log_le_log_iff (zero_lt_one.trans hr') (by positivity), log_pow, Nat.cast_add_one]
      exact (div_le_iff₀ hlog).mp (Nat.lt_floor_add_one _).le
    exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log hp' (hm hle))) (log_nonneg hr'.le)

end StatMech
