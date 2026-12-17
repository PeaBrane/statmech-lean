module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import OAI.Analysis.KLS.Convexity.LogConcavity

@[expose] public section

/-!
# Exponential tails of log-concave variables

Manuscript `lem:exptail`. If `X` has log-concave survival functions `t ↦ P(t ≤ X)` and
`t ↦ P(t ≤ -X)` and `E X² ≤ σ²`, then `P(|X| > t) ≤ 2 e^{-κ t / σ}` for `t ≥ 0` and
`E e^{κ |X| / (2σ)} ≤ 3`, with `κ = log 3 / 4`. Chebyshev's inequality gives `P(X ≥ 2σ) ≤ 1/4` and
`P(X ≥ -2σ) ≥ 3/4`; concavity of `log S` across `[-2σ, t]` bounds `S(t)` for `t ≥ 2σ`; and the
layer-cake formula integrates the tail.
-/

namespace StatMech.LogConcave

noncomputable section

open MeasureTheory Set
open OAI.LeanBlast.KLS

/-- The tail rate `κ = log 3 / 4` of eq. `(exp)`. -/
def tailRate : ℝ := Real.log 3 / 4

theorem log_three_le : Real.log 3 ≤ Real.log 4 :=
  Real.log_le_log (by norm_num) (by norm_num)

theorem tailRate_pos : 0 < tailRate := by
  unfold tailRate
  have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  positivity

/-- A log-concave `S` with `S(-2σ) ≥ 3/4` and `S(2σ) ≤ 1/4` satisfies `S(t) ≤ e^{-κ t / σ}` for
`t ≥ 2σ`. -/
theorem logConcave_tail {S : ℝ → ℝ} (hS : IsLogConcaveFunction S) {σ : ℝ} (hσ : 0 < σ)
    (hlo : 3 / 4 ≤ S (-(2 * σ))) (hhi : S (2 * σ) ≤ 1 / 4) {t : ℝ} (ht : 2 * σ ≤ t) :
    S t ≤ Real.exp (-(tailRate * t / σ)) := by
  rcases eq_or_lt_of_le (hS.nonnegative t) with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  have htp : 0 < t + 2 * σ := by linarith
  set l := (t - 2 * σ) / (t + 2 * σ) with hl
  set m := 4 * σ / (t + 2 * σ) with hm
  have hl0 : 0 ≤ l := div_nonneg (by linarith) htp.le
  have hm0 : 0 ≤ m := div_nonneg (by linarith) htp.le
  have hlm : l + m = 1 := by rw [hl, hm]; field_simp; ring
  have hpt : l • (-(2 * σ)) + m • t = 2 * σ := by
    rw [hl, hm, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hlo' : 0 < S (-(2 * σ)) := by linarith
  have hc := hS.log_concave.2 (x := -(2 * σ)) hlo' (y := t) hpos hl0 hm0 hlm
  have hmid : 0 < S (2 * σ) := by
    have := hS.log_concave.1 (x := -(2 * σ)) hlo' (y := t) hpos hl0 hm0 hlm
    rwa [hpt] at this
  rw [hpt, smul_eq_mul, smul_eq_mul] at hc
  set L1 := Real.log (S (-(2 * σ)))
  set L2 := Real.log (S (2 * σ))
  set L3 := Real.log (S t)
  have hL1 : Real.log 3 - Real.log 4 ≤ L1 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) hlo
  have hL2 : L2 ≤ -Real.log 4 := by
    rw [← Real.log_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    exact Real.log_le_log hmid hhi
  have key : (t - 2 * σ) * L1 + 4 * σ * L3 ≤ (t + 2 * σ) * L2 := by
    have h := mul_le_mul_of_nonneg_left hc htp.le
    have e : (t + 2 * σ) * (l * L1 + m * L3) = (t - 2 * σ) * L1 + 4 * σ * L3 := by
      rw [hl, hm]; field_simp
    linarith
  have h1 := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ t - 2 * σ)
  have h2 := mul_le_mul_of_nonneg_left hL2 htp.le
  have h34 := log_three_le
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h4 : 4 * σ * L3 ≤ -(t * Real.log 3) := by nlinarith
  rw [← Real.exp_log hpos, Real.exp_le_exp, tailRate,
    show -(Real.log 3 / 4 * t / σ) = -(t * Real.log 3) / (4 * σ) by field_simp,
    le_div_iff₀ (by positivity)]
  linarith

section Abstract

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ}
  {σ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Chebyshev at `2σ`. -/
theorem measure_two_sigma_le (hX : Measurable X) (hσ : 0 < σ)
    (h2 : ∫⁻ y, ENNReal.ofReal (X y ^ 2) ∂μ ≤ ENNReal.ofReal (σ ^ 2)) :
    μ {y | 2 * σ ≤ |X y|} ≤ ENNReal.ofReal (1 / 4) := by
  have hε : ENNReal.ofReal (4 * σ ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc μ {y | 2 * σ ≤ |X y|} ≤ μ {y | ENNReal.ofReal (4 * σ ^ 2) ≤ ENNReal.ofReal (X y ^ 2)} := by
        refine measure_mono fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        have hy : 2 * σ ≤ |X y| := hy
        have := mul_le_mul hy hy (by positivity) (abs_nonneg _)
        rw [← sq_abs (X y)]
        nlinarith
    _ ≤ (∫⁻ y, ENNReal.ofReal (X y ^ 2) ∂μ) / ENNReal.ofReal (4 * σ ^ 2) :=
        meas_ge_le_lintegral_div (hX.pow_const 2).ennreal_ofReal.aemeasurable hε
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (σ ^ 2) / ENNReal.ofReal (4 * σ ^ 2) := by gcongr
    _ = ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

theorem toReal_add_compl {s : Set α} (hs : MeasurableSet s) :
    (μ s).toReal + (μ sᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), prob_add_prob_compl hs,
    ENNReal.toReal_one]

/-- One-sided exponential tail for `t ≥ 2σ`. -/
theorem measure_le_tail (hX : Measurable X) (hσ : 0 < σ)
    (hS : IsLogConcaveFunction fun t ↦ (μ {y | t ≤ X y}).toReal)
    (hc : μ {y | 2 * σ ≤ |X y|} ≤ ENNReal.ofReal (1 / 4)) {t : ℝ} (ht : 2 * σ ≤ t) :
    μ {y | t ≤ X y} ≤ ENNReal.ofReal (Real.exp (-(tailRate * t / σ))) := by
  have hhi : (μ {y | 2 * σ ≤ X y}).toReal ≤ 1 / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((measure_mono (μ := μ) (s := {y | 2 * σ ≤ X y}) (t := {y | 2 * σ ≤ |X y|})
        fun ⦃y⦄ hy ↦ (show 2 * σ ≤ |X y| from
        hy.trans (le_abs_self _))).trans hc)
  have hlo : 3 / 4 ≤ (μ {y | -(2 * σ) ≤ X y}).toReal := by
    have hm : MeasurableSet {y | X y < -(2 * σ)} := measurableSet_lt hX measurable_const
    have hcompl : {y | X y < -(2 * σ)}ᶜ = {y | -(2 * σ) ≤ X y} := by
      ext y; simp
    have h := toReal_add_compl (μ := μ) hm
    rw [hcompl] at h
    have : (μ {y | X y < -(2 * σ)}).toReal ≤ 1 / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num)
        ((measure_mono (μ := μ) (s := {y | X y < -(2 * σ)}) (t := {y | 2 * σ ≤ |X y|})
        fun ⦃y⦄ hy ↦ (show 2 * σ ≤ |X y| by
          change X y < -(2 * σ) at hy
          rw [abs_of_neg (by linarith)]; linarith)).trans hc)
    linarith
  have h := logConcave_tail hS hσ hlo hhi ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {y | t ≤ X y})]
  exact ENNReal.ofReal_le_ofReal h

/-- `2 e^{-κ t / σ} ≥ 1` for `0 ≤ t ≤ 2σ`. -/
theorem one_le_two_mul_exp (hσ : 0 < σ) {t : ℝ} (ht : t ≤ 2 * σ) :
    1 ≤ 2 * Real.exp (-(tailRate * t / σ)) := by
  have h1 : tailRate * t / σ ≤ Real.log 2 := by
    rw [div_le_iff₀ hσ, tailRate]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := log_three_le
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(tailRate * t / σ)) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- Two-sided exponential tail. -/
theorem measure_abs_tail (hX : Measurable X) (hσ : 0 < σ)
    (h2 : ∫⁻ y, ENNReal.ofReal (X y ^ 2) ∂μ ≤ ENNReal.ofReal (σ ^ 2))
    (hS : IsLogConcaveFunction fun t ↦ (μ {y | t ≤ X y}).toReal)
    (hS' : IsLogConcaveFunction fun t ↦ (μ {y | t ≤ -X y}).toReal) (t : ℝ) :
    μ {y | t < |X y|} ≤ ENNReal.ofReal (2 * Real.exp (-(tailRate * t / σ))) := by
  rcases le_or_gt t (2 * σ) with hts | hts
  · calc μ {y | t < |X y|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (one_le_two_mul_exp hσ hts)
  have hc := measure_two_sigma_le hX hσ h2
  have hc' : μ {y | 2 * σ ≤ |(-X) y|} ≤ ENNReal.ofReal (1 / 4) := by
    simpa only [Pi.neg_apply, abs_neg] using hc
  have h2' : ∫⁻ y, ENNReal.ofReal ((-X) y ^ 2) ∂μ ≤ ENNReal.ofReal (σ ^ 2) := by
    simpa only [Pi.neg_apply, neg_sq] using h2
  have hA := measure_le_tail hX hσ hS hc hts.le
  have hB := measure_le_tail (X := -X) hX.neg hσ hS' hc' hts.le
  calc μ {y | t < |X y|} ≤ μ ({y | t ≤ X y} ∪ {y | t ≤ (-X) y}) := by
        refine measure_mono fun ⦃y⦄ (hy : t < |X y|) ↦ ?_
        rcases le_or_gt 0 (X y) with h | h
        · left; rw [abs_of_nonneg h] at hy; exact hy.le
        · right; rw [abs_of_neg h] at hy; exact hy.le
    _ ≤ μ {y | t ≤ X y} + μ {y | t ≤ (-X) y} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(tailRate * t / σ))) +
          ENNReal.ofReal (Real.exp (-(tailRate * t / σ))) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * Real.exp (-(tailRate * t / σ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- Exponential moment: `E e^{κ |X| / (2σ)} ≤ 3`. -/
theorem lintegral_exp_abs_le (hX : Measurable X) (hσ : 0 < σ)
    (htail : ∀ t, 0 ≤ t → μ {y | t < |X y|} ≤ ENNReal.ofReal (2 * Real.exp (-(tailRate * t / σ)))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (tailRate * |X y| / (2 * σ))) ∂μ ≤ 3 := by
  set c := tailRate / (2 * σ) with hc
  have hc0 : 0 < c := div_pos tailRate_pos (by positivity)
  have hcx : ∀ x, tailRate * x / (2 * σ) = c * x := fun x ↦ by rw [hc]; ring
  have hκ : ∀ t, tailRate * t / σ = 2 * c * t := fun t ↦ by rw [hc]; field_simp
  set g : ℝ → ℝ := fun s ↦ c * Real.exp (c * s) with hg
  have hgc : Continuous g := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hG : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, g s = Real.exp (c * x) - 1 := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (c * s))
      (fun s _ ↦ by
        have := ((hasDerivAt_id s).const_mul c).exp
        simpa [hg, mul_comm] using this)
      (hgc.intervalIntegrable _ _)]
    simp
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ (f := fun y ↦ |X y|)
    (ae_of_all _ fun y ↦ abs_nonneg _) (hX.norm.aemeasurable) (g := g)
    (fun t _ ↦ hgc.intervalIntegrable _ _) (ae_of_all _ fun t ↦ by positivity)
  simp only [hG] at hlayer
  have hsplit : ∀ y, ENNReal.ofReal (Real.exp (c * |X y|)) =
      1 + ENNReal.ofReal (Real.exp (c * |X y|) - 1) := by
    intro y
    have h1 : 0 ≤ Real.exp (c * |X y|) - 1 := by
      have := Real.one_le_exp (mul_nonneg hc0.le (abs_nonneg (X y)))
      linarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1]
    ring_nf
  simp_rw [hcx, hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hlayer]
  -- Integrate the tail bound.
  have hint : IntegrableOn (fun t ↦ 2 * c * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hval : ∫ t in Ioi (0 : ℝ), 2 * c * Real.exp (-c * t) = 2 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    field_simp
    simp
  calc 1 + ∫⁻ t in Ioi 0, μ {y | t < |X y|} * ENNReal.ofReal (g t)
      ≤ 1 + ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * c * Real.exp (-c * t)) := by
        gcongr 1 + ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        calc μ {y | t < |X y|} * ENNReal.ofReal (g t)
            ≤ ENNReal.ofReal (2 * Real.exp (-(tailRate * t / σ))) * ENNReal.ofReal (g t) := by
              gcongr; exact htail t (le_of_lt ht)
          _ = ENNReal.ofReal (2 * c * Real.exp (-c * t)) := by
              rw [← ENNReal.ofReal_mul (by positivity), hκ, hg]
              congr 1
              have : Real.exp (-c * t) = Real.exp (-(2 * c * t)) * Real.exp (c * t) := by
                rw [← Real.exp_add]; ring_nf
              rw [this]; ring
    _ = 1 + ENNReal.ofReal 2 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun t ↦ by positivity), hval]
    _ = 3 := by
        rw [ENNReal.ofReal_ofNat]; norm_num

end Abstract

end

end StatMech.LogConcave
