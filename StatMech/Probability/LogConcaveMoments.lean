module

public import Mathlib.MeasureTheory.Integral.Layercake
public import OAI.Analysis.KLS.Convexity.LogConcavity
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! A nonnegative variable with log-concave survival has second moment at most
twice the square of its mean. -/
@[expose] public section
noncomputable section
open MeasureTheory Set OAI.LeanBlast.KLS
open scoped ENNReal
namespace StatMech.LogConcave

/-! ### Second moments from log-concave survival -/

section Abstract

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {R : α → ℝ}

theorem measure_le_eq_one (hR : ∀ᵐ y ∂μ, 0 ≤ R y) : μ {y | 0 ≤ R y} = 1 := by
  refine le_antisymm prob_le_one ?_
  have h0 : μ {y | 0 ≤ R y}ᶜ = 0 := by
    rw [ae_iff] at hR
    simpa [compl_ofPred] using hR
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ ≤ μ {y | 0 ≤ R y} + μ {y | 0 ≤ R y}ᶜ := measure_univ_le_add_compl _
    _ = μ {y | 0 ≤ R y} := by rw [h0, add_zero]

/-- A log-concave survival function with `S(0) = 1` is submultiplicative. -/
theorem survival_add_le (hS : IsLogConcaveFunction fun t ↦ (μ {y | t ≤ R y}).toReal)
    (hR : ∀ᵐ y ∂μ, 0 ≤ R y) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    μ {y | x + z ≤ R y} ≤ μ {y | x ≤ R y} * μ {y | z ≤ R y} := by
  have h1 := measure_le_eq_one hR
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [h1]
  rcases eq_or_lt_of_le hz with rfl | hz'
  · simp [h1]
  set S : ℝ → ℝ := fun t ↦ (μ {y | t ≤ R y}).toReal with hSdef
  have hS0 : S 0 = 1 := by simp [S, h1]
  set l := x / (x + z) with hl
  have hxz : 0 < x + z := by linarith
  have hl0 : 0 < l := div_pos hx' hxz
  have hl1 : l < 1 := (div_lt_one hxz).2 (by linarith)
  have ha := hS.rpow_le (x + z) 0 hl0 hl1
  have hb := hS.rpow_le (x + z) 0 (sub_pos.2 hl1) (by linarith)
  simp only [smul_eq_mul, mul_zero, add_zero] at ha hb
  change S (x + z) ^ l * S 0 ^ (1 - l) ≤ S (l * (x + z)) at ha
  change S (x + z) ^ (1 - l) * S 0 ^ (1 - (1 - l)) ≤ S ((1 - l) * (x + z)) at hb
  have e1 : l * (x + z) = x := by rw [hl]; field_simp
  have e2 : (1 - l) * (x + z) = z := by rw [hl]; field_simp; ring
  rw [hS0, Real.one_rpow, mul_one, e1] at ha
  rw [hS0, Real.one_rpow, mul_one, e2] at hb
  have hSn : 0 ≤ S (x + z) := ENNReal.toReal_nonneg
  have hreal : S (x + z) ≤ S x * S z := by
    calc S (x + z) = S (x + z) ^ (l + (1 - l)) := by rw [add_sub_cancel, Real.rpow_one]
      _ = S (x + z) ^ l * S (x + z) ^ (1 - l) := Real.rpow_add' hSn (by norm_num)
      _ ≤ S x * S z := mul_le_mul ha hb (Real.rpow_nonneg hSn _) ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact hreal

end Abstract

/-- For a measurable submultiplicative `S` on `(0, ∞)`, `∫ t S(t) ≤ (∫ S)²`. -/
theorem lintegral_mul_le_sq {S : ℝ → ℝ≥0∞} (hS : Measurable S)
    (hsub : ∀ x z, 0 < x → 0 < z → S (x + z) ≤ S x * S z) :
    ∫⁻ t in Ioi 0, S t * ENNReal.ofReal t ≤ (∫⁻ t in Ioi 0, S t) ^ 2 := by
  -- `∫_{t>0} t S(t) = ∫_{x>0} ∫_{t>x} S(t)`.
  have hswap : ∫⁻ t in Ioi 0, S t * ENNReal.ofReal t =
      ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t) := by
    have hm : Measurable (Function.uncurry fun x t : ℝ ↦
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t)) :=
      (hS.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have : (fun x ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t)) =
        (Iio t).indicator fun _ ↦ S t := by
      ext x; simp [indicator, mem_ofPred_eq]
    rw [this, lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  -- The inner integral is a translate.
  have hshift : ∀ x, 0 < x → ∫⁻ t in Ioi 0, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t)
      = ∫⁻ z in Ioi 0, S (x + z) := by
    intro x hx
    have e1 : ∀ t, 0 < t → {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t) =
        (Ioi x).indicator S t := fun t _ ↦ by simp [indicator, mem_ofPred_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hx.le,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rw [← lintegral_add_left_eq_self (μ := volume) _ x]
    congr 1
    ext z
    by_cases hz : 0 < z
    · simp [indicator, hz]
    · have : ¬ x < x + z := by linarith [not_lt.1 hz]
      simp [indicator, hz, this]
  rw [hswap]
  calc ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ S p.2) (x, t)
      = ∫⁻ x in Ioi 0, ∫⁻ z in Ioi 0, S (x + z) := setLIntegral_congr_fun measurableSet_Ioi hshift
    _ ≤ ∫⁻ x in Ioi 0, ∫⁻ z in Ioi 0, S x * S z :=
        setLIntegral_mono' measurableSet_Ioi fun x hx ↦
          setLIntegral_mono' measurableSet_Ioi fun z hz ↦ hsub x z hx hz
    _ = ∫⁻ x in Ioi 0, S x * ∫⁻ z in Ioi 0, S z :=
        setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ lintegral_const_mul _ hS
    _ = (∫⁻ t in Ioi 0, S t) ^ 2 := by rw [lintegral_mul_const _ hS, sq]


section Abstract

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {R : α → ℝ}

/-- A nonnegative variable with log-concave survival has `E R² ≤ 2 (E R)²`. -/
theorem lintegral_sq_le (hRm : Measurable R) (hR : ∀ᵐ y ∂μ, 0 ≤ R y)
    (hS : IsLogConcaveFunction fun t ↦ (μ {y | t ≤ R y}).toReal) :
    ∫⁻ y, ENNReal.ofReal (R y ^ 2) ∂μ ≤ 2 * (∫⁻ y, ENNReal.ofReal (R y) ∂μ) ^ 2 := by
  have h2 := lintegral_rpow_eq_lintegral_meas_le_mul μ hR hRm.aemeasurable (p := 2) two_pos
  have h1 := lintegral_eq_lintegral_meas_le μ hR hRm.aemeasurable
  have hanti : Antitone fun t ↦ μ {y | t ≤ R y} := fun s t hst ↦
    measure_mono fun y hy ↦ le_trans hst hy
  have hkey := lintegral_mul_le_sq hanti.measurable fun x z hx hz ↦
    survival_add_le hS hR hx.le hz.le
  have e : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [e, Real.rpow_one, Real.rpow_two, ENNReal.ofReal_ofNat] at h2
  rw [h2, h1]
  gcongr

end Abstract

end StatMech.LogConcave
