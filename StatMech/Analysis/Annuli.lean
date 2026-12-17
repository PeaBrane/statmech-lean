module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a logarithmic growth exponent from increments on fixed-ratio annuli.
The starting radius is chosen *after* the ratio, with no uniform convergence assumption. -/
@[expose] public section
open Filter Real Topology
namespace StatMech.Annuli

variable {F : ℕ → ℝ} {α δ : ℝ}

/-- Partial annuli cost just an additive constant by monotonicity. -/
theorem fixed_ratio_bound (hm : Monotone F) (ha : 0 ≤ α) (hd : 0 < δ)
    {M : ℕ} (hM : 1 < M)
    (step : ∀ᶠ r in atTop, |F (r * M) - F r - α * log M| ≤ δ * log M) :
    ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, |F R - α * log R| ≤ C + δ * log R := by
  have hlog : 0 < log M := log_pos (by exact_mod_cast hM)
  have hm0 : 0 < M := by omega
  have pow := tendsto_pow_atTop_atTop_of_one_lt hM
  obtain ⟨k, hk⟩ := eventually_atTop.1 (pow.eventually step)
  let D := |F (M ^ k) - α * log (↑(M ^ k : ℕ))|
  have along (j : ℕ) (hj : k ≤ j) :
      |F (M ^ j) - α * log (↑(M ^ j : ℕ))| ≤ D + δ * log (↑(M ^ j : ℕ)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      exact le_add_of_nonneg_right (mul_nonneg hd.le (log_nonneg (by exact_mod_cast Nat.one_le_pow k M hm0)))
    | succ j hj ih =>
      have hs := abs_le.mp (hk j hj)
      have ht := abs_le.mp ih
      rw [pow_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨D + (α + δ) * log M, ?_⟩
  filter_upwards [eventually_ge_atTop (M ^ k)] with R hR
  have hR1 : 1 ≤ R := le_trans (Nat.one_le_pow k M hm0) hR
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near hR1 hM
  have hj : k ≤ j := by
    by_contra! h
    exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right hm0 h) hR)) hhi
  have hl := abs_le.mp (along j hj)
  have hu := abs_le.mp (along (j + 1) (by omega))
  have hll := log_le_log (by positivity : (0 : ℝ) < ↑(M ^ j : ℕ))
    (show (↑(M ^ j : ℕ) : ℝ) ≤ R by exact_mod_cast hlo)
  have hlu := log_le_log (by positivity : (0 : ℝ) < R)
    (show (R : ℝ) ≤ ↑(M ^ (j + 1) : ℕ) by exact_mod_cast hhi.le)
  have he : log (↑(M ^ (j + 1) : ℕ)) = log (↑(M ^ j : ℕ)) + log M := by
    rw [pow_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have ha' := mul_le_mul_of_nonneg_left hll ha
  have hb' := mul_le_mul_of_nonneg_left hll hd.le
  have ha'' := mul_le_mul_of_nonneg_left hlu ha
  rw [he] at hu ha''
  apply abs_le.mpr
  constructor
  · linarith [hm hlo, mul_nonneg hd.le hlog.le]
  · linarith [hm hhi.le]

/-- Ratios may be chosen separately for every tolerance. -/
theorem exponent (hm : Monotone F) (ha : 0 ≤ α)
    (h : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, 1 < M ∧
      ∀ᶠ r in atTop, |F (r * M) - F r - α * log M| ≤ δ * log M) :
    Tendsto (fun R : ℕ ↦ F R / log R) atTop (𝓝 α) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM, step⟩ := h (ε / 2) (by positivity)
  obtain ⟨C, hC⟩ := fixed_ratio_bound hm ha (by positivity) hM step
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hC, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (C / (ε / 2)))] with R hb hl hc
  change 0 < log (R : ℝ) at hl
  have hc' := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hc
  rw [Real.dist_eq, div_sub' hl.ne', abs_div, abs_of_pos hl, div_lt_iff₀ hl]
  change C < log (R : ℝ) * (ε / 2) at hc'
  rw [mul_comm (log (R : ℝ)) α]
  linarith

end StatMech.Annuli
