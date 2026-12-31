module

public import StatMech.SpinGlass.PowerLaw.MetricProduct
public import StatMech.SpinGlass.PowerLaw.MetricField

/-! Identify the final hybrid expectation with the released masked crossing field. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StatMech.SpinGlass.PowerLaw.Metric

private theorem independent_prod_fst {E Ω T : Type} [Fintype E] [MeasurableSpace Ω]
    [MeasurableSpace T] (Q : Measure Ω) (R : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {I : E → Ω → Bool} (hm : ∀ e, Measurable (I e))
    (hi : iIndepFun I Q) : iIndepFun (fun e (x : Ω × T) ↦ I e x.1) (Q.prod R) := by
  have hp {U : Type} [MeasurableSpace U] (g : Ω → U) (hg : Measurable g) :
      (Q.prod R).map (g ∘ Prod.fst) = Q.map g := by
    rw [← Measure.map_map hg measurable_fst, measurePreserving_fst.map_eq]
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun e ↦ ((hm e).comp measurable_fst).aemeasurable)).2 ?_
  calc
    _ = Q.map (fun ω e ↦ I e ω) := hp _ (Measurable.of_eval hm)
    _ = Measure.pi (fun e ↦ Q.map (I e)) := hi.map_fun_eq_pi_map fun e ↦ (hm e).aemeasurable
    _ = _ := congrArg Measure.pi (funext fun e ↦ (hp (I e) (hm e)).symm)

namespace MaskedProduct

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B] {n : ℕ}

/-- If the selected scores are the crossing spin products, the matched Gaussian
hybrid has precisely the law of the masked field at strength `exp z` for the
negative overlap-product test. -/
theorem exists_field (q : MaskedProduct (CrossMask.Spins A B) n)
    (idx : Fin n ≃ A × B) (I : A × B → q.Ω → Bool)
    (hI : ∀ e, Measurable (I e)) (hi : iIndepFun I q.Q) {p z c : ℝ}
    (hmean : ∀ e, (∫ ω, CrossMask.bit (I e ω) ∂q.Q) = p)
    (hactive : ∀ i ω, ω ∈ q.active i ↔ I (idx i) ω = true)
    (hscore : ∀ i s, q.score i s = CrossMask.rankOne s (idx i))
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (hc : ∀ i, (c ^ 2).toNNReal ≤ (q.θ i ^ 2).toNNReal * v i)
    (hz : Real.exp z = c * Real.sqrt (Fintype.card A * (Fintype.card B : ℝ))) :
    ∃ f : MaskedField A B p z, f.test = q.expectation (fun i ↦ gaussianReal (m i) (v i))
      (fun s t ↦ max 0 (-CrossMask.productOverlap s t)) := by
  let R := Measure.pi fun i ↦ gaussianReal (q.θ i * m i)
    ((q.θ i ^ 2).toNNReal * v i - (c ^ 2).toNNReal)
  let f : MaskedField A B p z := {
    Ω := q.Ω × (Fin n → ℝ)
    P := q.Q.prod R
    mask e x := I e x.1
    measurable_mask e := (hI e).comp measurable_fst
    independent := independent_prod_fst q.Q R hI hi
    mean e := by rw [integral_fun_fst (fun ω ↦ CrossMask.bit (I e ω)), hmean]; simp
    prior x s := (q.coefficientWeight x).mass s
    prior_nonneg x := (q.coefficientWeight x).nonneg
    prior_pos x := by
      by_contra! h
      exact (q.coefficientWeight x).pos.not_ge (sum_nonpos fun s _ ↦ h s)
    measurable_prior := q.measurable_coefficientWeight }
  refine ⟨f, ?_⟩
  let e : (Fin n → ℝ) ≃ᵐ (A × B → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) idx
  let E := (MeasurableEquiv.refl f.Ω).prodCongr e
  have hE : MeasurePreserving E (f.P.prod (chanGaussian (Fin n))) f.joint :=
    (MeasurePreserving.id f.P).prod (measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) idx)
  have hweight (x : f.Ω × (Fin n → ℝ)) :
      f.weight (E x) = bondTilt (q.coefficientWeight x.1)
        (fun s ↦ ∑ i, (q.active i).indicator (fun _ ↦ x.2 i) x.1.1 * q.score i s) c := by
    apply Weight.ext
    funext s
    change (q.coefficientWeight x.1).mass s *
      Real.exp (Real.exp z * ∑ j, e x.2 j * CrossMask.label (fun j ↦ I j x.1.1) s j) = _
    simp only [bondTilt, mul_sum]
    rw [← idx.sum_comp (fun j ↦ Real.exp z *
      (e x.2 j * CrossMask.label (fun k ↦ I k x.1.1) s j))]
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    have hidx : e x.2 (idx i) = x.2 i :=
      MeasurableEquiv.piCongrLeft_apply_apply idx (β := fun _ ↦ ℝ) x.2 i
    rw [hidx, hscore i, hz]
    by_cases h : x.1.1 ∈ q.active i
    · simp only [CrossMask.label, CrossMask.bit, (hactive i _).mp h, ite_true, one_mul,
        Set.indicator_of_mem h]
      have hpos : 0 < Real.sqrt (Fintype.card A * (Fintype.card B : ℝ)) := by positivity
      field_simp
    · have hfalse : I (idx i) x.1.1 ≠ true := fun h' ↦ h ((hactive i _).mpr h')
      simp [CrossMask.label, CrossMask.bit, hfalse, h]
  rw [f.test_eq, ← hE.integral_comp' (fun x ↦ ReplicaVariance.pairMean (f.weight x)
      (fun s t ↦ max 0 (-CrossMask.productOverlap s t))), q.expectation_release m v c hc]
  simp only [hweight]
  rfl

/-- A uniform chain bound with the released field as its final endpoint. The
initial endpoint is the actual product-mixture expectation once the failed
contributions are put into `q.prior`. -/
theorem gaussianFieldChain {K : ℝ} (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : MaskedProduct (CrossMask.Spins A B) n)
      (idx : Fin n ≃ A × B) (I : A × B → q.Ω → Bool),
      (∀ e, Measurable (I e)) → iIndepFun I q.Q → ∀ p z c : ℝ,
      (∀ e, (∫ ω, CrossMask.bit (I e ω) ∂q.Q) = p) →
      (∀ i ω, ω ∈ q.active i ↔ I (idx i) ω = true) →
      (∀ i s, q.score i s = CrossMask.rankOne s (idx i)) →
      ∀ (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)],
      (∀ j, ∀ᵐ x ∂μ j, x ∈ Set.Icc (-K) K) →
      (∀ i, (c ^ 2).toNNReal ≤ (q.θ i ^ 2).toNNReal * (variance id (μ i)).toNNReal) →
      Real.exp z = c * Real.sqrt (Fintype.card A * (Fintype.card B : ℝ)) →
      ∀ u : ℝ, (∀ i, |q.θ i| ≤ u) → ∃ f : MaskedField A B p z,
        ReplacementChain (q.expectation μ (fun s t ↦ max 0 (-CrossMask.productOverlap s t)))
          f.test n u M := by
  obtain ⟨M, hM, chain⟩ := gaussianChain hK
  refine ⟨M, hM, ?_⟩
  intro q idx I hI hi p z c hmean hactive hscore μ _ hb hc hz u hθ
  obtain ⟨f, hf⟩ := q.exists_field idx I hI hi hmean hactive hscore
    (fun i ↦ ∫ x, x ∂μ i) (fun i ↦ (variance id (μ i)).toNNReal) hc hz
  refine ⟨f, ?_⟩
  rw [hf]
  apply chain q μ hb _ CrossMask.product_test_bound u hθ
  intro i s
  rw [hscore, CrossMask.rankOne, abs_mul]
  cases s.1 (idx i).1 <;> cases s.2 (idx i).2 <;> norm_num [Tilt.sign]

end MaskedProduct
end StatMech.SpinGlass.PowerLaw.Metric
