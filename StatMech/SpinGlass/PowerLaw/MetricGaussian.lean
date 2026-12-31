module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Positivity

/-! Moment matching and the independent Gaussian split on a selected bond. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StatMech.SpinGlass.PowerLaw.Metric

/-- The multiplier used in place of a successful draw in the replacement chain. -/
def matchedGaussian (μ : Measure ℝ) : Measure ℝ :=
  gaussianReal (∫ x, x ∂μ) (variance id μ).toNNReal

instance (μ : Measure ℝ) : IsProbabilityMeasure (matchedGaussian μ) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))

private theorem gaussian_integrable_abs_cube (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ |x| ^ 3) (gaussianReal m v) := by
  have h : MemLp id (3 : ℝ≥0∞) (gaussianReal m v) := memLp_id_gaussianReal 3
  simpa only [id_eq, Real.norm_eq_abs] using h.integrable_norm_pow'

/-- The bounded component and its Gaussian replacement agree in the first and second
raw moments. -/
theorem matchedGaussian_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    (∫ x, x ∂μ) = (∫ x, x ∂matchedGaussian μ) ∧
      (∫ x, x ^ 2 ∂μ) = ∫ x, x ^ 2 ∂matchedGaussian μ := by
  constructor
  · simp [matchedGaussian]
  let m := ∫ x, x ∂μ
  let v := (variance id μ).toNNReal
  have hG : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have h := variance_eq_sub hG
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)] at h
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at h
  have hμ' := variance_eq_sub hμ
  simp only [id_eq, Pi.pow_apply] at hμ'
  change (∫ x, x ^ 2 ∂μ) = ∫ x, x ^ 2 ∂gaussianReal m v
  linarith

/-- A bound for the sum of third absolute moments, uniform over all successful laws
supported in `[-K,K]`. The failure law is absent from the estimate. -/
theorem matchedGaussian_uniform_cube {K : ℝ} (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ Set.Icc (-K) K) →
      MemLp id 2 μ ∧ Integrable (fun x ↦ |x| ^ 3) μ ∧
        Integrable (fun x ↦ |x| ^ 3) (matchedGaussian μ) ∧
        (∫ x, |x| ^ 3 ∂μ) + (∫ x, |x| ^ 3 ∂matchedGaussian μ) ≤ M := by
  let G := gaussianReal 0 1
  let J := ∫ x, |x| ^ 3 ∂G
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have hG : Integrable (fun x ↦ |x| ^ 3) G := gaussian_integrable_abs_cube 0 1
  refine ⟨K ^ 3 + 4 * K ^ 3 * (1 + J), by positivity, ?_⟩
  intro μ _ hb
  let m := ∫ x, x ∂μ
  let v := (variance id μ).toNNReal
  let s := Real.sqrt (variance id μ)
  have hb' : ∀ᵐ x ∂μ, ‖id x‖ ≤ K := by
    filter_upwards [hb] with x hx
    simpa only [id_eq, Real.norm_eq_abs] using abs_le.mpr hx
  have hμ (q : ℝ≥0∞) : MemLp id q μ :=
    MemLp.of_bound measurable_id.aestronglyMeasurable K hb'
  have hiμ : Integrable (fun x ↦ |x| ^ 3) μ := by
    simpa only [Real.norm_eq_abs, id_eq] using (hμ 3).integrable_norm_pow'
  have hiν : Integrable (fun x ↦ |x| ^ 3) (matchedGaussian μ) :=
    gaussian_integrable_abs_cube m v
  refine ⟨hμ 2, hiμ, hiν, ?_⟩
  have hm : |m| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_integral_le_of_norm_le_const hb') (by simp)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hvs : s ^ 2 = variance id μ := Real.sq_sqrt (variance_nonneg _ _)
  have hs : s ≤ K := by
    have hv := variance_le_sq_of_bounded hb (measurable_id.aemeasurable (μ := μ))
    rw [show (K - -K) / 2 = K by ring] at hv
    change variance id μ ≤ K ^ 2 at hv
    rw [← hvs] at hv
    nlinarith
  have hg : G.map (fun x ↦ m + s * x) = matchedGaussian μ := by
    rw [show (fun x ↦ m + s * x) = (m + ·) ∘ (s * ·) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    have : NNReal.mk (s ^ 2) (sq_nonneg s) = v := by
      apply NNReal.eq
      exact hvs.trans (Real.coe_toNNReal _ (variance_nonneg _ _)).symm
    simpa only [mul_zero, zero_add, mul_one, matchedGaussian] using congrArg (gaussianReal m) this
  have horig : (∫ x, |x| ^ 3 ∂μ) ≤ K ^ 3 := by
    have h := integral_mono_ae hiμ (integrable_const (K ^ 3)) ?_
    · simpa using h
    filter_upwards [hb] with x hx
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _
  have hnew : (∫ x, |x| ^ 3 ∂matchedGaussian μ) ≤ 4 * K ^ 3 * (1 + J) := by
    rw [← hg, integral_map (by fun_prop) (by fun_prop)]
    have hi : Integrable (fun x ↦ |m + s * x| ^ 3) G :=
      (integrable_map_measure (by fun_prop) (by fun_prop)).mp (hg ▸ hiν)
    have h := integral_mono hi
      (((integrable_const (1 : ℝ)).add hG).const_mul (4 * K ^ 3)) ?_
    · simpa [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hG, J] using h
    intro x
    have hx : |m + s * x| ≤ K * (1 + |x|) := by
      calc
        _ ≤ |m| + s * |x| := by simpa [abs_mul, abs_of_nonneg hs₀] using abs_add_le m (s * x)
        _ ≤ K + K * |x| := add_le_add hm (mul_le_mul_of_nonneg_right hs (abs_nonneg x))
        _ = K * (1 + |x|) := by ring
    have hc : (1 + |x|) ^ 3 ≤ 4 * (1 + |x| ^ 3) := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 + |x| by positivity) (sq_nonneg (1 - |x|))]
    calc
      _ ≤ (K * (1 + |x|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ ≤ 4 * K ^ 3 * (1 + |x| ^ 3) := by
        rw [mul_pow]
        simpa only [mul_left_comm 4 (K ^ 3), mul_assoc] using
          mul_le_mul_of_nonneg_left hc (pow_nonneg hK.le 3)
  exact add_le_add horig hnew

/-- Remove a common centered field of coefficient `c` from the scaled matched law.
The first coordinate carries the remaining mean and variance and the second is an
independent standard normal. -/
theorem gaussian_split (m : ℝ) (v : ℝ≥0) (a c : ℝ)
    (hc : (c ^ 2).toNNReal ≤ (a ^ 2).toNNReal * v) :
    ((gaussianReal (a * m) ((a ^ 2).toNNReal * v - (c ^ 2).toNNReal)).prod
      (gaussianReal 0 1)).map (fun x : ℝ × ℝ ↦ x.1 + c * x.2) =
      (gaussianReal m v).map (a * ·) := by
  let Q := gaussianReal (a * m) ((a ^ 2).toNNReal * v - (c ^ 2).toNNReal)
  let G := gaussianReal 0 1
  have hf : HasLaw Prod.fst Q (Q.prod G) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := Q) (ν := G)).map_eq⟩
  have hg : HasLaw Prod.snd G (Q.prod G) :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := Q) (ν := G)).map_eq⟩
  have hind : IndepFun Prod.fst (fun x : ℝ × ℝ ↦ c * x.2) (Q.prod G) :=
    indepFun_prod (X := id) (Y := (c * ·)) measurable_id (by fun_prop)
  have hsq (x : ℝ) : NNReal.mk (x ^ 2) (sq_nonneg x) = (x ^ 2).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg x)).symm
  change (Q.prod G).map (Prod.fst + fun x ↦ c * x.2) = (gaussianReal m v).map (a * ·)
  rw [gaussianReal_map_const_mul,
    gaussianReal_add_gaussianReal_of_indepFun hind hf (gaussianReal_const_mul hg c)]
  simp only [mul_zero, add_zero, mul_one]
  exact congrArg (gaussianReal (a * m)) (by rw [hsq c, hsq a, tsub_add_cancel_of_le hc])

/-- Releasing the same coefficient on every coordinate preserves the joint law of
the scaled matched Gaussians, including coordinates with zero residual variance. -/
theorem gaussian_split_pi {E : Type*} [Fintype E] (m a : E → ℝ) (v : E → ℝ≥0) (c : ℝ)
    (hc : ∀ i, (c ^ 2).toNNReal ≤ (a i ^ 2).toNNReal * v i) :
    ((Measure.pi fun i ↦ gaussianReal (a i * m i)
        ((a i ^ 2).toNNReal * v i - (c ^ 2).toNNReal)).prod
      (Measure.pi fun _ : E ↦ gaussianReal 0 1)).map (fun x i ↦ x.1 i + c * x.2 i) =
      Measure.pi (fun i ↦ (gaussianReal (m i) (v i)).map (a i * ·)) := by
  let R i := gaussianReal (a i * m i) ((a i ^ 2).toNNReal * v i - (c ^ 2).toNNReal)
  let G' := fun _ : E ↦ gaussianReal 0 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ E
  let f (x : E → ℝ × ℝ) (i : E) := (x i).1 + c * (x i).2
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ E R G').symm e
  have hm : Measurable (fun x : ℝ × ℝ ↦ x.1 + c * x.2) := by fun_prop
  have hf : Measurable f := Measurable.of_eval fun i ↦ hm.comp (measurable_pi_apply i)
  change ((Measure.pi R).prod (Measure.pi G')).map (f ∘ e.symm) = _
  rw [← Measure.map_map hf e.symm.measurable, he.map_eq]
  change (Measure.pi fun i ↦ (R i).prod (G' i)).map (fun x i ↦ (x i).1 + c * (x i).2) = _
  rw [Measure.pi_map_pi (fun _ ↦ hm.aemeasurable)]
  congr 1
  funext i
  exact gaussian_split (m i) (v i) (a i) c (hc i)

end StatMech.SpinGlass.PowerLaw.Metric
