module

public import StatMech.SpinGlass.PowerLaw.MetricChain
public import StatMech.SpinGlass.PowerLaw.MetricGaussian
import Mathlib.Algebra.BigOperators.Fin

/-! A replacement chain for independent successful draws with arbitrary residual disorder. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StatMech.SpinGlass.PowerLaw.Metric

/-- The prior includes all contributions from failed draws. Successful draws are
independent of the residual sample, which includes the mask. -/
structure MaskedProduct (S : Type) [Fintype S] (n : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  Q : Measure Ω
  [prob : IsProbabilityMeasure Q]
  prior : Ω → Weight S
  prior_measurable : ∀ s, Measurable fun ω ↦ (prior ω).mass s
  active : Fin n → Set Ω
  active_measurable : ∀ e, MeasurableSet (active e)
  θ : Fin n → ℝ
  score : Fin n → S → ℝ

attribute [instance] MaskedProduct.space MaskedProduct.prob

namespace MaskedProduct

variable {S : Type} [Fintype S] {n : ℕ}

/-- The exponent coefficient on a successful draw, zero on a failure. -/
def coeff (p : MaskedProduct S n) (i : Fin n) : p.Ω → ℝ :=
  (p.active i).indicator (fun _ ↦ p.θ i)

private theorem measurable_coeff (p : MaskedProduct S n) (i : Fin n) :
    Measurable (p.coeff i) := measurable_const.indicator (p.active_measurable i)

/-- Both replicas use the same values of the mask and the selected draws. -/
def weight (p : MaskedProduct S n) (x : p.Ω × (Fin n → ℝ)) : Weight S :=
  bondTilt (p.prior x.1) (fun s ↦ ∑ i, p.coeff i x.1 * x.2 i * p.score i s) 1

theorem measurable_weight (p : MaskedProduct S n) (s : S) :
    Measurable fun x ↦ (p.weight x).mass s := by
  simp only [weight, bondTilt, one_mul]
  have h (i : Fin n) : Measurable fun x : p.Ω × (Fin n → ℝ) ↦ p.coeff i x.1 :=
    (p.measurable_coeff i).comp measurable_fst
  have h' : Measurable fun x : p.Ω × (Fin n → ℝ) ↦ (p.prior x.1).mass s :=
    (p.prior_measurable s).comp measurable_fst
  fun_prop

/-- The hybrid expectation with one specified successful law per bond. -/
def expectation (p : MaskedProduct S n) (μ : Fin n → Measure ℝ) (F : S → S → ℝ) : ℝ :=
  ∫ x, ReplicaVariance.pairMean (p.weight x) F ∂p.Q.prod (Measure.pi μ)

private def frozenWeight (p : MaskedProduct S (n + 1)) (i : Fin (n + 1))
    (x : p.Ω × (Fin n → ℝ)) : Weight S :=
  bondTilt (p.prior x.1)
    (fun s ↦ ∑ j, p.coeff (i.succAbove j) x.1 * x.2 j * p.score (i.succAbove j) s) 1

private theorem measurable_frozenWeight (p : MaskedProduct S (n + 1)) (i : Fin (n + 1)) (s : S) :
    Measurable fun x ↦ (p.frozenWeight i x).mass s := by
  simp only [frozenWeight, bondTilt, one_mul]
  have h (j : Fin n) : Measurable fun x : p.Ω × (Fin n → ℝ) ↦ p.coeff (i.succAbove j) x.1 :=
    (p.measurable_coeff _).comp measurable_fst
  have h' : Measurable fun x : p.Ω × (Fin n → ℝ) ↦ (p.prior x.1).mass s :=
    (p.prior_measurable s).comp measurable_fst
  fun_prop

private theorem weight_insert (p : MaskedProduct S (n + 1)) (i : Fin (n + 1))
    (x : p.Ω × (Fin n → ℝ)) (z : ℝ) :
    p.weight (x.1, i.insertNth z x.2) =
      bondTilt (p.frozenWeight i x) (p.score i) (p.coeff i x.1 * z) := by
  apply Weight.ext
  funext s
  simp only [weight, frozenWeight, bondTilt, one_mul, mul_assoc, ← Real.exp_add]
  rw [Fin.sum_univ_succAbove _ i]
  simp [add_comm]

private theorem integral_insert {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (μ : Fin (n + 1) → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin (n + 1)) (f : Ω × (Fin (n + 1) → ℝ) → ℝ)
    (hf : Integrable f (Q.prod (Measure.pi μ))) :
    (∫ x, f x ∂Q.prod (Measure.pi μ)) =
      ∫ x, ∫ z, f (x.1, i.insertNth z x.2) ∂μ i
        ∂Q.prod (Measure.pi fun j ↦ μ (i.succAbove j)) := by
  let R := Measure.pi fun j ↦ μ (i.succAbove j)
  let e : (Ω × (Fin (n + 1) → ℝ)) ≃ᵐ (Ω × (Fin n → ℝ)) × ℝ :=
    ((MeasurableEquiv.refl Ω).prodCongr ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).trans
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm
  have hp : MeasurePreserving e (Q.prod (Measure.pi μ)) ((Q.prod R).prod (μ i)) :=
    ((MeasurePreserving.id Q).prod ((measurePreserving_piFinSuccAbove μ i).trans
      Measure.measurePreserving_swap)).trans
      ((measurePreserving_prodAssoc Q R (μ i)).symm MeasurableEquiv.prodAssoc)
  have h := hp.symm e
  exact (h.integral_comp' f).symm.trans (integral_prod _ (h.integrable_comp_of_integrable hf))

private theorem expectation_freeze (p : MaskedProduct S (n + 1))
    (μ : Fin (n + 1) → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin (n + 1))
    (F : S → S → ℝ) (hF : ∀ s t, |F s t| ≤ 1) :
    p.expectation μ F = ∫ x, ∫ z, bondPair (p.frozenWeight i x) (p.score i) F
      ((p.active i).indicator (fun _ ↦ p.θ i) x.1 * z) ∂μ i
      ∂p.Q.prod (Measure.pi fun j ↦ μ (i.succAbove j)) := by
  unfold expectation
  rw [integral_insert p.Q μ i _ (integrable_pairMean _ p.measurable_weight hF)]
  simp only [weight_insert, coeff, bondPair]

private def hybrid (μ ν : Fin n → Measure ℝ) (k : ℕ) (j : Fin n) : Measure ℝ :=
  if j.val < k then ν j else μ j

private instance (μ ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (ν j)] (k : ℕ) (j : Fin n) :
    IsProbabilityMeasure (hybrid μ ν k j) := by
  unfold hybrid
  split <;> infer_instance

/-- Replace independent draws one coordinate at a time. On failed coordinates there is
no change, even if the residual prior depends on all the failed values and all masks. -/
theorem replacementChain (p : MaskedProduct S n) (μ ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (F : S → S → ℝ) (hF : ∀ s t, |F s t| ≤ 1) {u M : ℝ}
    (hθ : ∀ i, |p.θ i| ≤ u) (hs : ∀ i s, |p.score i s| ≤ 1)
    (hiμ : ∀ i, Integrable (fun z ↦ |z| ^ 3) (μ i))
    (hiν : ∀ i, Integrable (fun z ↦ |z| ^ 3) (ν i))
    (h₁ : ∀ i, (∫ z, z ∂μ i) = ∫ z, z ∂ν i)
    (h₂ : ∀ i, (∫ z, z ^ 2 ∂μ i) = ∫ z, z ^ 2 ∂ν i)
    (h₃ : ∀ i, (∫ z, |z| ^ 3 ∂μ i) + (∫ z, |z| ^ 3 ∂ν i) ≤ M) :
    ReplacementChain (p.expectation μ F) (p.expectation ν F) n u M := by
  refine ⟨⟨S, inferInstance, F, fun k ↦ p.expectation (hybrid μ ν k) F, hF, ?_, ?_, ?_⟩⟩
  · rfl
  · change p.expectation (hybrid μ ν n) F = p.expectation ν F
    rw [show hybrid μ ν n = ν by funext j; simp [hybrid, j.is_lt]]
  cases n with
  | zero => intro k hk; omega
  | succ n =>
    intro k hk
    let i : Fin (n + 1) := ⟨k, hk⟩
    have hl : hybrid μ ν k i = μ i := by simp [hybrid, i]
    have hr : hybrid μ ν (k + 1) i = ν i := by simp [hybrid, i]
    have heq (j : Fin n) :
        hybrid μ ν (k + 1) (i.succAbove j) = hybrid μ ν k (i.succAbove j) := by
      have hne : (i.succAbove j).val ≠ k := fun h ↦ Fin.succAbove_ne i j (Fin.ext h)
      have hlt : (i.succAbove j).val < k + 1 ↔ (i.succAbove j).val < k := by omega
      simp only [hybrid, hlt]
    let R := Measure.pi fun j ↦ hybrid μ ν k (i.succAbove j)
    have hgood (x : p.Ω × (Fin n → ℝ)) :
        (Prod.fst ⁻¹' p.active i).indicator (fun _ ↦ p.θ i) x =
          (p.active i).indicator (fun _ ↦ p.θ i) x.1 := by
      by_cases h : x.1 ∈ p.active i
      · have h' : x ∈ Prod.fst ⁻¹' p.active i := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      · have h' : x ∉ Prod.fst ⁻¹' p.active i := h
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
    refine ⟨{
      Ω := p.Ω × (Fin n → ℝ)
      P := p.Q.prod R
      prob := inferInstance
      w := p.frozenWeight i
      measurable_weight := p.measurable_frozenWeight i
      good := Prod.fst ⁻¹' p.active i
      measurable_good := measurable_fst (p.active_measurable i)
      s := p.score i
      score := hs i
      t := p.θ i
      scale := hθ i
      μ := μ i
      ν := ν i
      probμ := inferInstance
      probν := inferInstance
      intμ := hiμ i
      intν := hiν i
      first := h₁ i
      second := h₂ i
      third := h₃ i
      left := ?_
      right := ?_ }⟩
    · simpa only [hl, R, hgood] using
        p.expectation_freeze (hybrid μ ν k) i F hF
    · simpa only [hr, heq, R, hgood] using
        p.expectation_freeze (hybrid μ ν (k + 1)) i F hF

/-- A single moment constant works for every masked product with the same bound on
the successful draws, irrespective of the number of candidate bonds. -/
theorem gaussianChain {K : ℝ} (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {S : Type} [Fintype S] {n : ℕ} (p : MaskedProduct S n)
      (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)],
      (∀ j, ∀ᵐ x ∂μ j, x ∈ Set.Icc (-K) K) →
      ∀ (F : S → S → ℝ), (∀ s t, |F s t| ≤ 1) → ∀ u : ℝ,
      (∀ j, |p.θ j| ≤ u) → (∀ j s, |p.score j s| ≤ 1) →
      ReplacementChain (p.expectation μ F) (p.expectation (fun j ↦ matchedGaussian (μ j)) F)
        n u M := by
  obtain ⟨M, hM, hb⟩ := matchedGaussian_uniform_cube hK
  refine ⟨M, hM, ?_⟩
  intro S _ n p μ _ hμ F hF u hθ hs
  have h i := hb (μ i) (hμ i)
  exact p.replacementChain μ (fun j ↦ matchedGaussian (μ j)) F hF hθ hs
    (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2.1)
    (fun i ↦ (matchedGaussian_moments (μ i) (h i).1).1)
    (fun i ↦ (matchedGaussian_moments (μ i) (h i).1).2) (fun i ↦ (h i).2.2.2)

/-- Tilt the residual prior by a vector already expressed in exponent units. -/
def coefficientWeight (p : MaskedProduct S n) (x : p.Ω × (Fin n → ℝ)) : Weight S :=
  bondTilt (p.prior x.1) (fun s ↦
    ∑ i, (p.active i).indicator (fun _ ↦ x.2 i) x.1 * p.score i s) 1

theorem measurable_coefficientWeight (p : MaskedProduct S n) (s : S) :
    Measurable fun x ↦ (p.coefficientWeight x).mass s := by
  have h (i : Fin n) : Measurable fun x : p.Ω × (Fin n → ℝ) ↦
      (p.active i).indicator (fun _ ↦ x.2 i) x.1 := by
    exact ((measurable_pi_apply i).comp measurable_snd).indicator
      (measurable_fst (p.active_measurable i))
  have h' : Measurable fun x : p.Ω × (Fin n → ℝ) ↦ (p.prior x.1).mass s :=
    (p.prior_measurable s).comp measurable_fst
  simp only [coefficientWeight, bondTilt, one_mul]
  fun_prop

private theorem weight_scale (p : MaskedProduct S n) (x : p.Ω × (Fin n → ℝ)) :
    p.weight x = p.coefficientWeight (x.1, fun i ↦ p.θ i * x.2 i) := by
  apply Weight.ext
  funext s
  simp only [weight, coefficientWeight, bondTilt, one_mul]
  congr 2
  exact sum_congr rfl fun i _ ↦ by
    by_cases h : x.1 ∈ p.active i
    · simp [coeff, h]
    · simp [coeff, h]

private theorem weight_release (p : MaskedProduct S n) (x : p.Ω × (Fin n → ℝ))
    (G : Fin n → ℝ) (c : ℝ) :
    p.coefficientWeight (x.1, fun i ↦ x.2 i + c * G i) =
      bondTilt (p.coefficientWeight x)
        (fun s ↦ ∑ i, (p.active i).indicator (fun _ ↦ G i) x.1 * p.score i s) c := by
  apply Weight.ext
  funext s
  simp only [coefficientWeight, bondTilt, one_mul, mul_assoc, ← Real.exp_add, mul_sum,
    ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun i _ ↦ by
    by_cases h : x.1 ∈ p.active i
    · simp only [Set.indicator_of_mem h]
      ring
    · simp [h]

/-- The final hybrid expectation is exactly the expectation after releasing a
common Gaussian coefficient on all successful bonds. The base weight keeps the
mask, the failed values, and the remaining Gaussian coefficients. -/
theorem expectation_release (p : MaskedProduct S n) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (c : ℝ) (hc : ∀ j, (c ^ 2).toNNReal ≤ (p.θ j ^ 2).toNNReal * v j) (F : S → S → ℝ) :
    p.expectation (fun i ↦ gaussianReal (m i) (v i)) F =
      ∫ x, ReplicaVariance.pairMean (bondTilt (p.coefficientWeight x.1)
        (fun s ↦ ∑ i, (p.active i).indicator (fun _ ↦ x.2 i) x.1.1 * p.score i s) c) F
      ∂(p.Q.prod (Measure.pi fun i ↦ gaussianReal (p.θ i * m i)
        ((p.θ i ^ 2).toNNReal * v i - (c ^ 2).toNNReal))).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let R := Measure.pi fun i ↦ gaussianReal (p.θ i * m i)
        ((p.θ i ^ 2).toNNReal * v i - (c ^ 2).toNNReal)
  let G := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μ := Measure.pi fun i ↦ gaussianReal (m i) (v i)
  let sc (x : Fin n → ℝ) (i : Fin n) := p.θ i * x i
  let addG (x : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) := x.1 i + c * x.2 i
  let f (x : p.Ω × (Fin n → ℝ)) := ReplicaVariance.pairMean (p.coefficientWeight x) F
  have hf : Measurable f := measurable_pairMean p.measurable_coefficientWeight
  have hsc : Measurable sc := Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  have hadd : Measurable addG := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  have hmap : μ.map sc = (R.prod G).map addG := by
    rw [show μ.map sc = Measure.pi (fun i ↦ (gaussianReal (m i) (v i)).map (p.θ i * ·)) by
      exact Measure.pi_map_pi (fun i ↦ (measurable_id.const_mul (p.θ i)).aemeasurable)]
    exact (gaussian_split_pi m p.θ v c hc).symm
  let e : (p.Ω × (Fin n → ℝ)) × (Fin n → ℝ) ≃ᵐ p.Ω × (Fin n → ℝ) × (Fin n → ℝ) :=
    MeasurableEquiv.prodAssoc
  have he := measurePreserving_prodAssoc p.Q R G
  have map_prod {T : Type} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
      (g : T → (Fin n → ℝ)) (hg : Measurable g) :
      p.Q.prod (ν.map g) = (p.Q.prod ν).map (Prod.map id g) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
  calc
    _ = ∫ x, f x ∂p.Q.prod (μ.map sc) := by
      rw [map_prod μ sc hsc, integral_map (by fun_prop) hf.aestronglyMeasurable]
      simp only [expectation, weight_scale, f, sc]
      rfl
    _ = ∫ x, f (x.1, addG x.2) ∂p.Q.prod (R.prod G) := by
      rw [hmap, map_prod (R.prod G) addG hadd,
        integral_map (by fun_prop) hf.aestronglyMeasurable]
      rfl
    _ = ∫ x, f (x.1.1, addG (x.1.2, x.2)) ∂(p.Q.prod R).prod G :=
      (he.integral_comp' (f := e) fun x ↦ f (x.1, addG x.2)).symm
    _ = _ := by simp only [f, addG, weight_release, R, G]

end MaskedProduct
end StatMech.SpinGlass.PowerLaw.Metric
