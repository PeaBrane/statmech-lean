module

public import StatMech.SpinGlass.PowerLaw.Rough
public import Mathlib.Probability.Moments.Variance

/-!
# Separation and terminal response for a real bond law

The single-edge estimate adapts the rank argument of ChatGPT and Chan Tin Ping,
*Low-temperature order in one-dimensional spin glasses with power-law interactions*,
QRS revision df3c65a, §8.2. A bounded component of positive variance supplies uniform
separation. We first freeze the remaining inputs and then integrate over their law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace StatMech.SpinGlass.PowerLaw

variable (P ν : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {p M s θ : ℝ}

/-- The component of mass `p` suffices. Neither the law `P` nor its residual part
needs to have a first moment. -/
theorem mixture_separation (hp : 0 < p) (hM : 0 < M) (hs : 0 < s)
    (hdom : ENNReal.ofReal p • ν ≤ P) (hb : ∀ᵐ y ∂ν, y ∈ Set.Icc (-M) M)
    (hv : s ^ 2 ≤ variance id ν) (x : ℝ) :
    p * s ^ 2 / (16 * M ^ 2) ≤ ∫ y, if s / 2 ≤ |x - y| then (1 : ℝ) else 0 ∂P := by
  let far := fun y ↦ if s / 2 ≤ |x - y| then (1 : ℝ) else 0
  have hi (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable far μ := by
    have hm : Measurable far :=
      Measurable.ite (measurableSet_le measurable_const
        ((show Continuous (fun y : ℝ ↦ |x - y|) by fun_prop).measurable))
        measurable_const measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun y ↦ by unfold far; split <;> simp)
  have hsM : s ≤ M := by
    have h := hv.trans (variance_le_sq_of_bounded hb measurable_id.aemeasurable)
    nlinarith
  -- For |x| > 2M every point of [-M,M] is far, so zero can serve as the center.
  let z := if |x| ≤ 2 * M then x else 0
  have hz : |z| ≤ 2 * M := by
    unfold z
    split
    · assumption
    rw [abs_zero]
    positivity
  have h : s ^ 2 ≤ (s / 2) ^ 2 + 9 * M ^ 2 * ∫ y, far y ∂ν := calc
    _ ≤ ∫ y, (z - y) ^ 2 ∂ν := by
      rw [← variance_const_sub measurable_id.aestronglyMeasurable z] at hv
      exact hv.trans (variance_le_expectation_sq
        (measurable_const.sub measurable_id).aestronglyMeasurable)
    _ ≤ ∫ y, ((s / 2) ^ 2 + 9 * M ^ 2 * far y) ∂ν := by
      refine integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg (z - y))
        ((integrable_const _).add ((hi ν).const_mul _)) ?_
      filter_upwards [hb] with y hy
      have hyM : |y| ≤ M := abs_le.mpr hy
      dsimp only [far]
      split
      next =>
        have hd : |z - y| ≤ 3 * M := (abs_sub _ _).trans (by linarith)
        have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rw [sq_abs] at hd'
        linarith only [hd', sq_nonneg s]
      next hnear =>
        have hx : |x| ≤ 2 * M := by
          have ht := abs_sub_le x y 0
          simp only [sub_zero] at ht
          linarith
        rw [show z = x from ite_eq_left hx, mul_zero, add_zero, ← sq_abs (x - y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hnear) 2
    _ = _ := by
      rw [integral_add (integrable_const _) ((hi ν).const_mul _), integral_const_mul]
      simp
  have hmono := integral_mono_measure hdom (.of_forall fun y ↦ by
    change 0 ≤ far y
    unfold far
    split <;> norm_num) (hi P)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul] at hmono
  refine le_trans ?_ hmono
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, sq_nonneg s]

/-- The rank estimate for a fixed spin prior and a bond with a bounded component. -/
theorem terminalResponse_mixture (w : BondPrior) (hp : 0 < p) (hM : 0 < M) (hs : 0 < s)
    (hθ : 0 ≤ θ) (hdom : ENNReal.ofReal p • ν ≤ P) (hb : ∀ᵐ y ∂ν, y ∈ Set.Icc (-M) M)
    (hv : s ^ 2 ≤ variance id ν) :
    responseConstant (p * s ^ 2 / (16 * M ^ 2)) (s / 2) * min 1 θ *
      (∫ x, (1 - w.mean (θ * x) ^ 2) ∂P) ≤ ∫ x, bondScore P x * w.mean (θ * x) ∂P :=
  terminalResponse_integral P w (by positivity) (by positivity) hθ
    (mixture_separation P ν hp hM hs hdom hb hv)

/-- Average the single-edge estimate over the other bonds and the independent spin prior.
Their joint law `Q` is arbitrary. Only the two frozen spin weights must be measurable. -/
theorem terminalResponse_mixture_prod {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (w : Ω → BondPrior)
    (hplus : Measurable fun ω ↦ (w ω).plus) (hminus : Measurable fun ω ↦ (w ω).minus)
    (hp : 0 < p) (hM : 0 < M) (hs : 0 < s) (hθ : 0 ≤ θ)
    (hdom : ENNReal.ofReal p • ν ≤ P) (hb : ∀ᵐ y ∂ν, y ∈ Set.Icc (-M) M)
    (hv : s ^ 2 ≤ variance id ν) :
    responseConstant (p * s ^ 2 / (16 * M ^ 2)) (s / 2) * min 1 θ *
      (∫ z, (1 - (w z.1).mean (θ * z.2) ^ 2) ∂Q.prod P) ≤
      ∫ z, bondScore P z.2 * (w z.1).mean (θ * z.2) ∂Q.prod P := by
  let m := fun z : Ω × ℝ ↦ (w z.1).mean (θ * z.2)
  have hm : Measurable m := by
    have ha : Measurable (fun z : Ω × ℝ ↦ (w z.1).plus * Real.exp (2 * (θ * z.2))) :=
      (hplus.comp measurable_fst).mul (by fun_prop)
    have hb' : Measurable (fun z : Ω × ℝ ↦ (w z.1).minus) := hminus.comp measurable_fst
    exact (ha.sub hb').div (ha.add hb')
  have hvar : Integrable (fun z ↦ 1 - m z ^ 2) (Q.prod P) := by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun z ↦ ?_)
    obtain ⟨hl, hr⟩ := (w z.1).mean_mem (θ * z.2)
    rw [Real.norm_eq_abs, abs_le]
    unfold m
    constructor <;> nlinarith
  have hscore : Integrable (fun z ↦ bondScore P z.2 * m z) (Q.prod P) := by
    refine Integrable.of_bound
      (((bondScore_measurable P).comp measurable_snd).mul hm).aestronglyMeasurable 1
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (bondScore_abs_le P _) (abs_le.mpr ((w z.1).mean_mem _))
      (abs_nonneg _) zero_le_one).trans (by simp)
  rw [integral_prod _ hvar, integral_prod _ hscore, ← integral_const_mul]
  exact integral_mono (hvar.integral_prod_left.const_mul _) hscore.integral_prod_left
    fun ω ↦ terminalResponse_mixture P ν (w ω) hp hM hs hθ hdom hb hv

end StatMech.SpinGlass.PowerLaw
