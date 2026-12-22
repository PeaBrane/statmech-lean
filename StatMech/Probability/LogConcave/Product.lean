module

public import StatMech.Probability.LogConcave.Concentration
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Products of log-concave laws under a log-concave tilt

Independent real variables whose common density has curvature `ρ > 0` keep that curvature when their
joint law is reweighted by a log-concave factor. Hence bounded Lipschitz functions concentrate under
the reweighted law with the constants of the product law. The reciprocal of a sum of exponentials of
linear forms, such as a reciprocal partition function, is a log-concave factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.LeanBlast.KLS (IsLogConcaveFunction isLogConcaveFunction_of_rpow_le)
namespace StatMech.LogConcave

/-- The probability law `γ` on the line has density `p` with curvature `ρ`, that is,
`p x * exp (ρ x² / 2)` is log-concave. The value `ρ = 0` gives all log-concave densities, and the
density may vanish outside an interval. -/
structure IsLaw (γ : Measure ℝ) (p : ℝ → ℝ) (ρ : ℝ) : Prop where
  measurable : Measurable p
  density : γ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  curvature : IsLogConcaveFunction fun x ↦ p x * Real.exp (ρ / 2 * x ^ 2)

theorem isLogConcaveFunction_const {E : Type*} [AddCommGroup E] [Module ℝ E] {c : ℝ}
    (hc : 0 ≤ c) : IsLogConcaveFunction fun _ : E ↦ c := by
  refine isLogConcaveFunction_of_rpow_le (fun _ ↦ hc) fun _ _ t h0 h1 ↦ ?_
  rw [← Real.rpow_add_of_nonneg hc h0.le (sub_pos.mpr h1).le, add_sub_cancel, Real.rpow_one]

/-- The standard Gaussian law has curvature one. -/
theorem isLaw_gaussian : IsLaw (gaussianReal 0 1) (gaussianPDFReal 0 1) 1 where
  measurable := measurable_gaussianPDFReal 0 1
  density := gaussianReal_of_var_ne_zero 0 one_ne_zero
  curvature := by
    have h : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.exp (1 / 2 * x ^ 2)) =
        fun _ ↦ (√(2 * Real.pi * (1 : NNReal)))⁻¹ := by
      funext x
      rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
      convert mul_one _
      rw [Real.exp_eq_one_iff]
      simp only [NNReal.coe_one]
      ring
    rw [h]
    exact isLogConcaveFunction_const (by positivity)

/-- The uniform law on `[-1, 1]` is log-concave. Its density has curvature zero in the interior, so
it is covered by the case `ρ = 0`. -/
theorem isLaw_uniform : IsLaw (ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1))
    ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ 1 / 2) 0 where
  measurable := measurable_const.indicator measurableSet_Icc
  density := by
    have h : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1 / 2) x)) =
        (Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2) := by
      funext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
    rw [h, withDensity_indicator measurableSet_Icc, withDensity_const, ProbabilityTheory.cond,
      Real.volume_Icc, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  curvature := by
    simp only [zero_div, zero_mul, Real.exp_zero, mul_one]
    refine isLogConcaveFunction_of_rpow_le (fun x ↦ Set.indicator_nonneg (by norm_num) x)
      fun x y t h0 h1 ↦ ?_
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · have hm : t • x + (1 - t) • y ∈ Set.Icc (-1 : ℝ) 1 :=
          convex_Icc _ _ hx hy h0.le (sub_pos.mpr h1).le (add_sub_cancel _ _)
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hm,
          ← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
      · rw [Set.indicator_of_notMem hy, Real.zero_rpow (sub_pos.mpr h1).ne', mul_zero]
        exact Set.indicator_nonneg (by norm_num) _
    · rw [Set.indicator_of_notMem hx, Real.zero_rpow h0.ne', zero_mul]
      exact Set.indicator_nonneg (by norm_num) _

namespace IsLaw

variable {γ : Measure ℝ} {p : ℝ → ℝ} {ρ : ℝ}

theorem nonneg (hp : IsLaw γ p ρ) (x : ℝ) : 0 ≤ p x :=
  nonneg_of_mul_nonneg_left (hp.curvature.nonnegative x) (Real.exp_pos _)

variable [IsProbabilityMeasure γ]

theorem integrable (hp : IsLaw γ p ρ) : Integrable p := by
  refine ⟨hp.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall hp.nonneg), ← setLIntegral_univ,
    ← withDensity_apply _ .univ, ← hp.density]
  exact measure_lt_top γ _

theorem measure_eq (hp : IsLaw γ p ρ) {s : Set ℝ} (hs : MeasurableSet s) :
    γ s = ENNReal.ofReal (∫ x, s.indicator p x) := by
  conv_lhs => rw [hp.density]
  rw [withDensity_apply _ hs, integral_indicator hs,
    ofReal_integral_eq_lintegral_ofReal hp.integrable.integrableOn (.of_forall hp.nonneg)]

variable {κ : Type*} [Fintype κ]

/-- The density of independent copies is the product of the densities. -/
theorem pi_eq (hp : IsLaw γ p ρ) : Measure.pi (fun _ : κ ↦ γ) =
    volume.withDensity fun x ↦ ENNReal.ofReal (∏ i, p (x i)) := by
  have hi : Integrable fun x : κ → ℝ ↦ ∏ i, p (x i) :=
    Integrable.fintype_prod fun _ ↦ hp.integrable
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hp.nonneg _),
    ← integral_indicator (.univ_pi hs)]
  have h : (Set.univ.pi s).indicator (fun x : κ → ℝ ↦ ∏ i, p (x i)) =
      fun x ↦ ∏ i, (s i).indicator p (x i) := by
    classical
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) p).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, -, hi⟩ : ∃ i, i ∈ Set.univ ∧ x i ∉ s i := by
        simpa only [Set.mem_pi, not_forall, exists_prop] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi p)).symm
  rw [h, integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun x _ ↦ hp.nonneg x) x]
  exact Finset.prod_congr rfl fun i _ ↦ (hp.measure_eq (hs i)).symm

theorem integral_pi (hp : IsLaw γ p ρ) (g : (κ → ℝ) → ℝ) :
    ∫ x, g x ∂(Measure.pi fun _ : κ ↦ γ) = ∫ x, (∏ i, p (x i)) * g x := by
  have hm : Measurable fun x : κ → ℝ ↦ ∏ i, p (x i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hp.measurable.comp (measurable_pi_apply i)
  rw [hp.pi_eq, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hp.nonneg (x i)), smul_eq_mul])

omit [IsProbabilityMeasure γ] in
theorem prod_curvature (hp : IsLaw γ p ρ) : HasCurvature (fun x : κ → ℝ ↦ ∏ i, p (x i)) ρ := by
  classical
  have h (s : Finset κ) : IsLogConcaveFunction fun x : κ → ℝ ↦
      ∏ i ∈ s, (p (x i) * Real.exp (ρ / 2 * x i ^ 2)) := by
    induction s using Finset.induction_on with
    | empty => simpa using isLogConcaveFunction_const zero_le_one
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hp.curvature.comp_linearMap (LinearMap.proj i)).mul ih
  unfold HasCurvature
  convert h Finset.univ using 2 with x
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

/-- **Concentration after a log-concave tilt.** Independent variables with a common density of
curvature `ρ > 0` are reweighted by a bounded log-concave factor `w` of mean one. A bounded function
that is `R`-Lipschitz in the Euclidean distance keeps the logarithmic moment bound `t² R² / (2 ρ)`
around its mean under the reweighted law. -/
theorem tilted_integral_exp_le (hp : IsLaw γ p ρ) (hρ : 0 < ρ) {w h : (κ → ℝ) → ℝ} {W M R : ℝ}
    (hw : IsLogConcaveFunction w) (hwm : Measurable w) (hwb : ∀ x, w x ≤ W)
    (hw1 : ∫ x, w x ∂(Measure.pi fun _ : κ ↦ γ) = 1) (hm : Measurable h) (hb : ∀ x, |h x| ≤ M)
    (hl : ∀ x y, |h x - h y| ≤ R * √(∑ i, (x i - y i) ^ 2)) (t : ℝ) :
    ∫ x, w x * Real.exp (t * h x) ∂(Measure.pi fun _ : κ ↦ γ) ≤
      Real.exp (t * ∫ x, w x * h x ∂(Measure.pi fun _ : κ ↦ γ)) *
        Real.exp (t ^ 2 * R ^ 2 / (2 * ρ)) := by
  have hpm : Measurable fun x : κ → ℝ ↦ ∏ i, p (x i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ hp.measurable.comp (measurable_pi_apply i)
  have hpi : Integrable fun x : κ → ℝ ↦ ∏ i, p (x i) :=
    Integrable.fintype_prod fun _ ↦ hp.integrable
  have hc : HasCurvature (fun x : κ → ℝ ↦ (∏ i, p (x i)) * w x) ρ := by
    have := hp.prod_curvature (κ := κ).mul hw
    unfold HasCurvature
    convert this using 2 with x
    ring
  have hi : Integrable fun x : κ → ℝ ↦ (∏ i, p (x i)) * w x :=
    hpi.mul_bdd (c := W) hwm.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonnegative x)]
      exact hwb x)
  rw [hp.integral_pi] at hw1
  have := hc.integral_exp_le hρ (hpm.mul hwm) hi hw1 hm hb hl t
  simpa only [hp.integral_pi, mul_assoc] using this

end IsLaw

/-- The reciprocal of a sum of exponentials of linear forms is log-concave, by Hölder's
inequality. -/
theorem isLogConcaveFunction_inv_sum_exp {E κ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype κ]
    (ℓ : κ → E →ₗ[ℝ] ℝ) : IsLogConcaveFunction fun x ↦ (∑ c, Real.exp (ℓ c x))⁻¹ := by
  have h0 (x : E) : 0 ≤ ∑ c, Real.exp (ℓ c x) := Finset.sum_nonneg fun c _ ↦ (Real.exp_pos _).le
  refine isLogConcaveFunction_of_rpow_le (fun x ↦ inv_nonneg.mpr (h0 x)) fun x y t ht0 ht1 ↦ ?_
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Real.zero_rpow ht0.ne']
  have hpos (x : E) : 0 < ∑ c, Real.exp (ℓ c x) :=
    Finset.sum_pos (fun c _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hs := sub_pos.mpr ht1
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun c ↦ Real.exp (t * ℓ c x)) (g := fun c ↦ Real.exp ((1 - t) * ℓ c y))
    (p := t⁻¹) (q := (1 - t)⁻¹) (Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ht0).mpr ht1, by simp⟩)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
  simp only [← Real.exp_mul, one_div, inv_inv] at hh
  have e1 (c : κ) : t * ℓ c x * t⁻¹ = ℓ c x := by field_simp
  have e2 (c : κ) : (1 - t) * ℓ c y * (1 - t)⁻¹ = ℓ c y := by field_simp
  simp only [e1, e2, ← Real.exp_add] at hh
  rw [Real.inv_rpow (h0 x), Real.inv_rpow (h0 y), ← mul_inv]
  refine inv_anti₀ (hpos _) ?_
  simpa only [map_add, map_smul, smul_eq_mul] using hh

end StatMech.LogConcave
