module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Recovering dilation ratios from logarithmic decay

The ratio must already converge to a strictly positive number. Telescoping
on a geometric progression identifies it without a sharp asymptotic amplitude.
-/
public section
open Filter Real Topology

namespace StatMech

theorem dilation_ratio_eq {p : ℝ → ℝ} {t a α : ℝ} (ht : 1 < t) (ha : 0 < a)
    (hp : ∀ᶠ r in atTop, 0 < p r)
    (hd : Tendsto (fun r ↦ -log (p r) / log r) atTop (𝓝 α))
    (hr : Tendsto (fun r ↦ p (t * r) / p r) atTop (𝓝 a)) :
    a = t ^ (-α) := by
  have ht' : 0 < t := zero_lt_one.trans ht
  have hpow := tendsto_pow_atTop_atTop_of_one_lt ht
  let F : ℕ → ℝ := fun i ↦ log (p (t ^ i))
  have hinc : Tendsto (fun i ↦ F (i + 1) - F i) atTop (𝓝 (log a)) := by
    refine ((hr.comp hpow).log ha.ne').congr' ?_
    filter_upwards [hpow.eventually hp, (hpow.comp (tendsto_add_atTop_nat 1)).eventually hp]
      with i h h'
    change 0 < p (t ^ (i + 1)) at h'
    change log (p (t * t ^ i) / p (t ^ i)) = _
    rw [← pow_succ', log_div h'.ne' h.ne']
  have hm := hinc.cesaro
  simp only [Finset.sum_range_sub] at hm
  have hzero : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * F 0) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (F 0)
      |>.congr (fun i ↦ mul_comm _ _)
  have hlim : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * F i) atTop (𝓝 (log a)) := by
    simpa only [mul_sub, sub_add_cancel, add_zero] using hm.add hzero
  have he : log a = -α * log t := by
    apply tendsto_nhds_unique hlim
    refine ((hd.comp hpow).neg.mul_const (log t)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hlog := log_pos ht
    change -(-log (p (t ^ i)) / log (t ^ i)) * log t = _
    rw [log_pow]
    unfold F
    field_simp
  rw [rpow_def_of_pos ht', ← exp_log ha, he, mul_comm]

end StatMech
