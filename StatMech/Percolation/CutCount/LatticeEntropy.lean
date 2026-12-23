module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import StatMech.Percolation.CutCount.Defs

/-!
# Bounds for the spanning tree entropy

The entropy `h_d` is at most `log (2 d)`, by the tangent of the logarithm at `2 d`. Two elementary
inequalities then compare `log (2 d) / (d - 1)` with `log d` and with `c log (d / c)`.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace StatMech.CutCount.LatticeEntropy

variable {d : ℕ}

theorem integral_cos_eq_zero : ∫ t in Set.Icc (0 : ℝ) 1, cos (2 * π * t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ (by positivity : (2 * π : ℝ) ≠ 0), integral_cos]
  simp

/-- The uniform measure on the unit cube is a product. -/
theorem restrict_eq (d : ℕ) : (volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1) =
    Measure.pi fun _ ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

scoped instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  ⟨by simp⟩

theorem integral_cos_coordinate (i : Fin d) :
    ∫ x in Set.Icc (0 : Fin d → ℝ) 1, cos (2 * π * x i) = 0 := by
  have h := measurePreserving_eval
    (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1)) i
  have hc : Continuous fun t : ℝ ↦ cos (2 * π * t) := by fun_prop
  rw [restrict_eq]
  have h1 := integral_map (μ := Measure.pi fun _ : Fin d ↦
    (volume : Measure ℝ).restrict (Set.Icc 0 1)) h.measurable.aemeasurable
    (f := fun t : ℝ ↦ cos (2 * π * t)) hc.aestronglyMeasurable
  rw [h.map_eq, integral_cos_eq_zero] at h1
  exact h1.symm

theorem one_le_log (hd : 2 ≤ d) : 1 ≤ log (2 * d) := by
  have h1 : log 4 ≤ log (2 * d) := by
    refine log_le_log (by norm_num) ?_
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : log 4 = 2 * log 2 := by
    rw [← log_rpow two_pos]
    norm_num
  linarith [log_two_gt_d9]

/-- The entropy is at most `log (2 d)`. -/
theorem entropy_le (hd : 2 ≤ d) : entropy d ≤ log (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog := one_le_log hd
  by_cases hi : Integrable (fun x : Fin d → ℝ ↦ log (2 * d - 2 * ∑ i, cos (2 * π * x i)))
      (volume.restrict (Set.Icc 0 1))
  swap
  · rw [entropy, integral_undef hi]
    linarith
  have : IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1)) := by
    rw [restrict_eq]
    infer_instance
  have hc (i : Fin d) : Integrable (fun x : Fin d → ℝ ↦ cos (2 * π * x i))
      (volume.restrict (Set.Icc 0 1)) := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x ↦ by
      rw [norm_eq_abs]
      exact abs_cos_le_one _)
    exact (by fun_prop : Continuous fun x : Fin d → ℝ ↦ cos (2 * π * x i)).aestronglyMeasurable
  have hs := (integrable_finsetSum univ fun i _ ↦ hc i).const_mul (d : ℝ)⁻¹
  have hle (x : Fin d → ℝ) : log (2 * d - 2 * ∑ i, cos (2 * π * x i)) ≤
      log (2 * d) - (d : ℝ)⁻¹ * ∑ i, cos (2 * π * x i) := by
    set s := ∑ i, cos (2 * π * x i)
    have hsd : s ≤ d := (sum_le_sum fun i _ ↦ cos_le_one _).trans (by simp)
    have h2 : (d : ℝ)⁻¹ * s = 1 - (2 * d - 2 * s) / (2 * d) := by
      field_simp
      ring
    rcases eq_or_lt_of_le hsd with h | h
    · rw [h, sub_self, log_zero, inv_mul_cancel₀ hd0.ne']
      linarith
    · have h1 : 0 < 2 * d - 2 * s := by linarith
      have h3 := log_le_sub_one_of_pos (div_pos h1 (by positivity : (0 : ℝ) < 2 * d))
      rw [log_div h1.ne' (by positivity)] at h3
      linarith
  calc entropy d ≤ ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
        (log (2 * d) - (d : ℝ)⁻¹ * ∑ i, cos (2 * π * x i)) :=
        integral_mono hi ((integrable_const _).sub hs) hle
    _ = log (2 * d) := by
        rw [integral_sub (integrable_const _) hs, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ hc i]
        simp [integral_cos_coordinate]

/-! ### Comparison with the entropies of invariant spaces -/

theorem primal_scalar (hd : 3 ≤ d) : log (2 * d) / (d - 1) ≤ log d := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by linarith)]
  have h1 : log (2 * d) ≤ 2 * log d := by
    rw [← log_rpow (by linarith)]
    refine log_le_log (by linarith) ?_
    norm_num
    nlinarith
  have h2 : 0 ≤ log d := log_nonneg (by linarith)
  nlinarith

theorem log_four_le (hd : 4 ≤ d) : ((d : ℝ) - 2) * log 4 ≤ d * log (d / 2) := by
  have hd0 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : 0 < log 4 := log_pos (by norm_num)
  by_cases h : 8 ≤ d
  · have h8 : (8 : ℝ) ≤ d := by exact_mod_cast h
    have h1 : log 4 ≤ log (d / 2) := log_le_log (by norm_num) (by linarith)
    nlinarith
  have key (a b : ℕ) (x : ℝ) (hx : 0 < x) (h : (4 : ℝ) ^ a ≤ x ^ b) : a * log 4 ≤ b * log x := by
    rw [← log_pow, ← log_pow]
    exact log_le_log (by positivity) h
  obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  · convert key 2 4 (4 / 2) (by norm_num) (by norm_num) using 2; norm_num
  · convert key 3 5 (5 / 2) (by norm_num) (by norm_num) using 2; norm_num
  · convert key 4 6 (6 / 2) (by norm_num) (by norm_num) using 2; norm_num
  · convert key 5 7 (7 / 2) (by norm_num) (by norm_num) using 2; norm_num

theorem dual_scalar {j c : ℕ} (hj : 1 ≤ j) (hc : 2 ≤ c) (hjc : j + c = d) (hd : 4 ≤ d) :
    j * (log (2 * d) / (d - 1)) ≤ c * log (d / c) := by
  have hd0 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdj : (d : ℝ) = j + c := by exact_mod_cast hjc.symm
  have h1 : log (2 * d) / (d - 1) ≤ 2 * log (d / 2) / (d - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h2 : log (2 * (d : ℝ)) = log (d / 2) + log 4 := by
      rw [← log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h3 := log_four_le hd
    rw [h2]
    linarith
  have hx : 2 / (d : ℝ) ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ 2 / d
    positivity
  have ha : 0 ≤ (j : ℝ) / (d - 2) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ ((c : ℝ) - 2) / (d - 2) := div_nonneg (by linarith) (by linarith)
  have hab : (j : ℝ) / (d - 2) + (c - 2) / (d - 2) = 1 := by
    rw [← add_div, div_eq_one_iff_eq (by linarith)]
    linarith
  have h2 := concaveOn_negMulLog.2 hx (Set.mem_Ici.mpr zero_le_one) ha hb hab
  have h3 : (j / ((d : ℝ) - 2)) • (2 / (d : ℝ)) + ((c - 2) / ((d : ℝ) - 2)) • (1 : ℝ) = c / d := by
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    have : (d : ℝ) ≠ 0 := by linarith
    simp only [smul_eq_mul]
    field_simp
    rw [hdj]
    ring
  rw [h3, negMulLog_one, smul_zero, add_zero, smul_eq_mul] at h2
  have h4 (x : ℝ) : negMulLog (x / d) = x / d * log (d / x) := by
    rw [negMulLog, ← inv_div (d : ℝ) x, log_inv, neg_mul_neg]
  rw [h4, h4] at h2
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ d)
  calc j * (log (2 * d) / (d - 1)) ≤ j * (2 * log (d / 2) / (d - 2)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = d * (j / (d - 2) * (2 / d * log (d / 2))) := by
        have : (d : ℝ) ≠ 0 := by linarith
        field_simp
    _ ≤ d * (c / d * log (d / c)) := h5
    _ = c * log (d / c) := by
        have : (d : ℝ) ≠ 0 := by linarith
        field_simp

end StatMech.CutCount.LatticeEntropy
