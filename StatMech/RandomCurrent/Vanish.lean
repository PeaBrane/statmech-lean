module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Removing the volume, segment length and separation cutoffs in the ghost estimate. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.RandomCurrent

/-- The infrared contribution in the bulk bound tends to zero with the segment length. -/
theorem tendsto_bulk_kernel (K : ℝ) :
    Tendsto (fun r : ℕ ↦ (1 + 2 * K * (1 + Real.log r)) / r) atTop (𝓝 0) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hone := hnat.const_div_atTop 1
  simpa only [Function.comp_def, id, add_div, mul_div_assoc, add_zero, mul_zero] using
    hone.add ((hone.add hlog).const_mul (2 * K))

/-- First let the volume tend to infinity at fixed separation and segment length.
This removes the exponential cost of the forced walk. Next send the segment length
to infinity, and finally let the separation tend to infinity. -/
theorem vanish_of_bulk (K t c : ℝ) (_hK : 0 ≤ K) (ht : 0 < t) (_hc : 0 ≤ c)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) {m : ℝ}
    (hm : ∀ s r : ℕ, 0 < s → 2 * s ≤ r → ∀ᶠ n in atTop,
      (max 0 (t ^ s * (m ^ 2 - K / s))) ^ 2 ≤
      (1 + 2 * K * (1 + Real.log r)) / r + (1 + c) ^ r * (r * a n)) :
    m = 0 := by
  apply (sq_nonpos_iff m).mp
  apply ge_of_tendsto ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop K)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with s hs
  apply sub_nonpos.mp
  refine nonpos_of_mul_nonpos_right ?_ (pow_pos ht s)
  refine (le_max_right 0 _).trans (le_of_eq ((sq_nonpos_iff _).mp ?_))
  apply ge_of_tendsto (tendsto_bulk_kernel K)
  filter_upwards [eventually_ge_atTop (2 * s)] with r hr
  have h := ((ha.const_mul (r : ℝ)).const_mul ((1 + c) ^ r)).const_add
    ((1 + 2 * K * (1 + Real.log r)) / r)
  rw [mul_zero, mul_zero, add_zero] at h
  exact ge_of_tendsto h (hm s r hs hr)

end StatMech.RandomCurrent
