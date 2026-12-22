module

public import StatMech.Probability.LogConcave.Product
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProductMeasure

/-!
# A small Gaussian tilt of a log-concave law

A log-concave law on the line may have curvature zero. Multiplying its density by
`exp (-ε x² / 2)` and normalizing gives curvature `ε`. The change is cheap: the logarithmic cost per
variable is at most `ε² m₄ / 8`, where `m₄` is the fourth moment, which is finite for every
log-concave law. So a mean under many independent copies of the law is controlled by an exponential
moment under copies of the tilted law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.LeanBlast.KLS (IsLogConcaveFunction)
namespace StatMech.LogConcave

private theorem pow_four_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 4 ≤ 24 * (2 / c) ^ 4 * Real.exp (c / 2 * x) := by
  have h := Real.pow_div_factorial_le_exp (c / 2 * x) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, div_le_iff₀ (by norm_num)] at h
  have e : x ^ 4 = (2 / c) ^ 4 * (c / 2 * x) ^ 4 := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

/-- An integrable log-concave density decays exponentially on the right. -/
private theorem exists_decay {p : ℝ → ℝ} (hc : IsLogConcaveFunction p) (hi : Integrable p) :
    ∃ A c R : ℝ, 0 ≤ A ∧ 0 < c ∧ 0 ≤ R ∧ ∀ x, R < x → p x ≤ A * Real.exp (-(c * x)) := by
  by_cases h0 : ∀ x, p x = 0
  · exact ⟨0, 1, 0, le_rfl, one_pos, le_rfl, fun x _ ↦ by rw [h0 x, zero_mul]⟩
  push Not at h0
  obtain ⟨a, ha⟩ := h0
  have ha : 0 < p a := (hc.nonnegative a).lt_of_ne' ha
  obtain ⟨R, hR, hpR⟩ : ∃ R, max a 0 < R ∧ p R ≤ p a * Real.exp (-1) := by
    by_contra! hcon
    have hfin := hi.measure_ge_lt_top (mul_pos ha (Real.exp_pos (-1)))
    refine absurd (measure_mono (μ := volume) (s := Set.Ioi (max a 0))
      (t := {x | p a * Real.exp (-1) ≤ p x}) fun x hx ↦ (hcon x hx).le) (not_le.mpr ?_)
    rw [Real.volume_Ioi]
    exact hfin
  have haR : a < R := (le_max_left _ _).trans_lt hR
  have hRa : 0 < R - a := sub_pos.mpr haR
  refine ⟨p a * Real.exp (a / (R - a)), (R - a)⁻¹, R, by positivity, by positivity,
    (le_max_right _ _).trans hR.le, fun x hx ↦ ?_⟩
  have hxa : 0 < x - a := by linarith
  set s := (x - R) / (x - a)
  have hs0 : 0 < s := div_pos (by linarith) hxa
  have hs1 : s < 1 := (div_lt_one hxa).mpr (by linarith)
  have hs : 1 - s = (R - a) / (x - a) := by
    simp only [s]
    field_simp
    ring
  have hmid : s • a + (1 - s) • x = R := by
    rw [hs]
    simp only [s, smul_eq_mul]
    field_simp
    ring
  have h1 := (hc.rpow_le a x hs0 hs1).trans (hmid ▸ hpR)
  have hq : 0 < 1 - s := sub_pos.mpr hs1
  have h2 : p x ^ (1 - s) ≤ (p a * Real.exp (-(1 - s)⁻¹)) ^ (1 - s) := by
    rw [Real.mul_rpow ha.le (Real.exp_pos _).le, ← Real.exp_mul, neg_mul, inv_mul_cancel₀ hq.ne']
    have e : p a = p a ^ s * p a ^ (1 - s) := by
      rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.rpow_pos_of_pos ha s)
    rw [← mul_assoc, ← e]
  refine ((Real.rpow_le_rpow_iff (hc.nonnegative x) (by positivity) hq).mp h2).trans_eq ?_
  rw [hs, inv_div, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem integrableOn_pow_four {p : ℝ → ℝ} (hc : IsLogConcaveFunction p)
    (hm : Measurable p) (hi : Integrable p) :
    IntegrableOn (fun x ↦ x ^ 4 * p x) (Set.Ioi 0) := by
  obtain ⟨A, c, R, hA, hc0, hR, h⟩ := exists_decay hc hi
  refine Integrable.mono' ((hi.integrableOn.const_mul (R ^ 4)).add
    ((exp_neg_integrableOn_Ioi 0 (half_pos hc0)).const_mul (A * (24 * (2 / c) ^ 4))))
    ((measurable_id.pow_const 4).mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 0 < x := hx
  have hp := hc.nonnegative x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change x ^ 4 * p x ≤ R ^ 4 * p x + A * (24 * (2 / c) ^ 4) * Real.exp (-(c / 2) * x)
  rcases le_or_gt x R with hxR | hxR
  · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxR 4) hp
    have : 0 ≤ A * (24 * (2 / c) ^ 4) * Real.exp (-(c / 2) * x) := by positivity
    linarith
  · have h1 := mul_le_mul (pow_four_le hc0 hx.le) (h x hxR) hp (by positivity)
    have e : 24 * (2 / c) ^ 4 * Real.exp (c / 2 * x) * (A * Real.exp (-(c * x))) =
        A * (24 * (2 / c) ^ 4) * Real.exp (-(c / 2) * x) := by
      have : Real.exp (-(c / 2) * x) = Real.exp (c / 2 * x) * Real.exp (-(c * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [this]
      ring
    rw [e] at h1
    have : 0 ≤ R ^ 4 * p x := by positivity
    linarith

variable {γ : Measure ℝ} [IsProbabilityMeasure γ] {p : ℝ → ℝ} {ρ : ℝ}

/-- Every log-concave law on the line has a finite fourth moment. -/
theorem IsLaw.integrable_pow_four (hp : IsLaw γ p 0) : Integrable (fun x ↦ x ^ 4) γ := by
  have hc : IsLogConcaveFunction p := by simpa using hp.curvature
  have hr := integrableOn_pow_four hc hp.measurable hp.integrable
  have hl := integrableOn_pow_four (p := fun x ↦ p (-x))
    (by simpa using hc.comp_linearMap (-LinearMap.id)) (hp.measurable.comp measurable_neg)
    hp.integrable.comp_neg
  have hl' : IntegrableOn (fun x ↦ x ^ 4 * p x) (Set.Iio 0) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x ↦ x ^ 4 * p (-x)) (s := Set.Ioi 0)
    have h' := h.mpr hl
    refine (h'.congr_fun (fun x _ ↦ ?_) (measurable_neg measurableSet_Ioi)).mono_set fun x hx ↦ ?_
    · simp [Function.comp, Even.neg_pow (by decide : Even 4)]
    · simpa using hx
  have hall : Integrable fun x ↦ x ^ 4 * p x := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
    exact hl'.union (hr.congr_set_ae Ioi_ae_eq_Ici.symm)
  rw [hp.density, integrable_withDensity_iff hp.measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hp.nonneg _)] using hall

/-- The law with density proportional to `exp (-ε x² / 2)` relative to `γ`. -/
def tilt (γ : Measure ℝ) (ε : ℝ) : Measure ℝ := γ.tilted fun x ↦ -(ε / 2 * x ^ 2)

/-- The tilt with `ε = 0` changes nothing. -/
theorem tilt_zero : tilt γ 0 = γ := by simp [tilt]

section Tilt

variable {ε : ℝ}

/-- The normalization of the tilt. -/
def tiltMass (γ : Measure ℝ) (ε : ℝ) : ℝ := ∫ x, Real.exp (-(ε / 2 * x ^ 2)) ∂γ

private theorem exp_le_one (hε : 0 ≤ ε) (x : ℝ) : Real.exp (-(ε / 2 * x ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem integrable_weight (hε : 0 ≤ ε) :
    Integrable (fun x ↦ Real.exp (-(ε / 2 * x ^ 2))) γ :=
  .of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_le_one hε x)

private theorem tiltMass_pos (hε : 0 ≤ ε) : 0 < tiltMass γ ε :=
  integral_exp_pos (integrable_weight hε)

theorem isProbabilityMeasure_tilt (hε : 0 ≤ ε) : IsProbabilityMeasure (tilt γ ε) :=
  isProbabilityMeasure_tilted (integrable_weight hε)

/-- The tilt adds `ε` to the curvature. -/
theorem IsLaw.tilted (hp : IsLaw γ p ρ) (hε : 0 ≤ ε) :
    IsLaw (tilt γ ε) (fun x ↦ p x * (Real.exp (-(ε / 2 * x ^ 2)) / tiltMass γ ε)) (ρ + ε) where
  measurable := hp.measurable.mul (by fun_prop)
  density := by
    have hw : Measurable fun x : ℝ ↦
        ENNReal.ofReal (Real.exp (-(ε / 2 * x ^ 2)) / tiltMass γ ε) := by fun_prop
    refine (congrArg (Measure.withDensity · fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-(ε / 2 * x ^ 2)) / tiltMass γ ε)) hp.density).trans ?_
    rw [← withDensity_mul _ hp.measurable.ennreal_ofReal hw]
    congr 1
    funext x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hp.nonneg x)]
  curvature := by
    have h := hp.curvature.const_mul (inv_pos.mpr (tiltMass_pos (γ := γ) hε))
    convert h using 2 with x
    have e : Real.exp ((ρ + ε) / 2 * x ^ 2) =
        Real.exp (ρ / 2 * x ^ 2) * Real.exp (ε / 2 * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, Real.exp_neg]
    field_simp

/-- The tilt of an even law is even. -/
theorem tilt_even (hγ : γ.map (fun x ↦ -x) = γ) (hε : 0 ≤ ε) :
    (tilt γ ε).map (fun x ↦ -x) = tilt γ ε := by
  have := isProbabilityMeasure_tilt (γ := γ) hε
  have hn : Measurable fun x : ℝ ↦ -x := measurable_neg
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [integral_map hn.aemeasurable g.continuous.aestronglyMeasurable]
  simp only [tilt, integral_tilted]
  conv_rhs => rw [← hγ]
  rw [integral_map hn.aemeasurable (by
    have := g.continuous.measurable
    fun_prop)]
  simp only [neg_sq, hγ]

private theorem exp_neg_le {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hs
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos s)]
  have h0 : 0 ≤ 1 - s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h h0)
  nlinarith [sq_nonneg (s ^ 2)]

/-- The logarithmic cost of the tilt per variable is of second order in `ε`. -/
private theorem cost_le (hp : IsLaw γ p 0) (hε : 0 ≤ ε) :
    ε / 2 * ∫ x, x ^ 2 ∂γ + Real.log (tiltMass γ ε) ≤ ε ^ 2 * (∫ x, x ^ 4 ∂γ) / 8 := by
  have h4 := hp.integrable_pow_four
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) γ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h4) (by fun_prop)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    change x ^ 2 ≤ 1 + x ^ 4
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2)]
  have h1 : tiltMass γ ε ≤ ∫ x, (1 - ε / 2 * x ^ 2 + ε ^ 2 / 8 * x ^ 4) ∂γ := by
    refine integral_mono (integrable_weight hε)
      (((integrable_const 1).sub (h2.const_mul _)).add (h4.const_mul _)) fun x ↦ ?_
    refine (exp_neg_le (by positivity)).trans_eq ?_
    ring
  have h12 : Integrable (fun x : ℝ ↦ 1 - ε / 2 * x ^ 2) γ :=
    (integrable_const 1).sub (h2.const_mul _)
  have h3 : ∫ x, (1 - ε / 2 * x ^ 2 + ε ^ 2 / 8 * x ^ 4) ∂γ =
      1 - ε / 2 * ∫ x, x ^ 2 ∂γ + ε ^ 2 / 8 * ∫ x, x ^ 4 ∂γ := by
    rw [integral_add h12 (h4.const_mul _),
      integral_sub (integrable_const 1) (h2.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
  have h5 := Real.log_le_sub_one_of_pos (tiltMass_pos (γ := γ) hε)
  rw [h3] at h1
  linarith

/-- **Change of law.** For independent variables with a log-concave law, the mean of a bounded
function is at most the logarithm of its exponential moment under the tilted law, plus
`ε² m₄ / 8` for every variable. -/
theorem IsLaw.integral_le_log (hp : IsLaw γ p 0) (hε : 0 ≤ ε) {κ : Type*} [Fintype κ]
    {y : (κ → ℝ) → ℝ} (hm : Measurable y) {C : ℝ} (hC : ∀ x, |y x| ≤ C) :
    ∫ x, y x ∂(Measure.pi fun _ : κ ↦ γ) ≤
      Fintype.card κ * (ε ^ 2 * (∫ x, x ^ 4 ∂γ) / 8) +
        Real.log (∫ x, Real.exp (y x) ∂(Measure.pi fun _ : κ ↦ tilt γ ε)) := by
  have := isProbabilityMeasure_tilt (γ := γ) hε
  have hz := tiltMass_pos (γ := γ) hε
  have h4 := hp.integrable_pow_four
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) γ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h4) (by fun_prop)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    change x ^ 2 ≤ 1 + x ^ 4
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2)]
  let ℓ (u : ℝ) : ℝ := -(ε / 2 * u ^ 2) - Real.log (tiltMass γ ε)
  have hℓ (u : ℝ) : Real.exp (ℓ u) = Real.exp (-(ε / 2 * u ^ 2)) / tiltMass γ ε := by
    rw [Real.exp_sub, Real.exp_log hz]
  have hℓi : Integrable ℓ γ := (h2.const_mul (ε / 2)).neg.sub (integrable_const _)
  have hℓ0 : ∫ u, ℓ u ∂γ = -(ε / 2 * ∫ x, x ^ 2 ∂γ + Real.log (tiltMass γ ε)) := by
    have h : Integrable (fun u : ℝ ↦ -(ε / 2 * u ^ 2)) γ := (h2.const_mul (ε / 2)).neg
    change ∫ u, (-(ε / 2 * u ^ 2) - Real.log (tiltMass γ ε)) ∂γ = _
    rw [integral_sub h (integrable_const _), integral_neg, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hℓe (i : κ) : Integrable (fun x : κ → ℝ ↦ ℓ (x i)) (Measure.pi fun _ : κ ↦ γ) :=
    integrable_comp_eval (μ := fun _ : κ ↦ γ) (i := i) hℓi
  have hyi : Integrable y (Measure.pi fun _ : κ ↦ γ) :=
    .of_bound hm.aestronglyMeasurable C (.of_forall hC)
  let F (x : κ → ℝ) : ℝ := y x + ∑ i, ℓ (x i)
  have hFi : Integrable F (Measure.pi fun _ : κ ↦ γ) :=
    hyi.add (integrable_finsetSum _ fun i _ ↦ hℓe i)
  have hexp (x : κ → ℝ) : Real.exp (F x) =
      (∏ i, (Real.exp (-(ε / 2 * x i ^ 2)) / tiltMass γ ε)) * Real.exp (y x) := by
    rw [Real.exp_add, Real.exp_sum, mul_comm]
    simp only [hℓ]
  have hFe : Integrable (fun x ↦ Real.exp (F x)) (Measure.pi fun _ : κ ↦ γ) := by
    refine .of_bound (by fun_prop) ((∏ _i : κ, (tiltMass γ ε)⁻¹) * Real.exp C)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_)
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))) (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ ↦ by positivity)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (exp_le_one hε _)
  have hchange : ∫ x, Real.exp (F x) ∂(Measure.pi fun _ : κ ↦ γ) =
      ∫ x, Real.exp (y x) ∂(Measure.pi fun _ : κ ↦ tilt γ ε) := by
    rw [hp.integral_pi, (hp.tilted hε).integral_pi]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [hexp, Finset.prod_mul_distrib, mul_assoc]
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ Set.mem_univ _) hFi hFe
  have h1 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hj)).mpr hj
  rw [hchange] at h1
  have h3 : ∫ x, F x ∂(Measure.pi fun _ : κ ↦ γ) = ∫ x, y x ∂(Measure.pi fun _ : κ ↦ γ) -
      Fintype.card κ * (ε / 2 * ∫ x, x ^ 2 ∂γ + Real.log (tiltMass γ ε)) := by
    have h5 (i : κ) : ∫ x : κ → ℝ, ℓ (x i) ∂(Measure.pi fun _ : κ ↦ γ) =
        -(ε / 2 * ∫ x, x ^ 2 ∂γ + Real.log (tiltMass γ ε)) := by
      rw [integral_comp_eval (μ := fun _ : κ ↦ γ) (i := i) hℓi.aestronglyMeasurable, hℓ0]
    rw [integral_add hyi (integrable_finsetSum _ fun i _ ↦ hℓe i),
      integral_finsetSum _ fun i _ ↦ hℓe i, Finset.sum_congr rfl fun i _ ↦ h5 i, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h3] at h1
  have h6 := mul_le_mul_of_nonneg_left (cost_le hp hε) (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  linarith

end Tilt

end StatMech.LogConcave
