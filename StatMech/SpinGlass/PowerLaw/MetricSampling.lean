module

public import StatMech.SpinGlass.PowerLaw.MetricFreeze
public import StatMech.SpinGlass.PowerLaw.MetricCoefficients

/-! Sampling one Gibbs spin leaves the disorder marginal, and its independence, intact. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatMech.SpinGlass.PowerLaw.Metric

namespace Ensemble

variable {V : Type} [Fintype V] [DecidableEq V] (e : Ensemble V)

/-- The joint law of the disorder and one Gibbs spin configuration. -/
def sample : Measure (e.Ω × (V → Bool)) :=
  ∑ σ, (e.P.withDensity fun ω ↦ ENNReal.ofReal ((e.w ω).prob σ)).map fun ω ↦ (ω, σ)

theorem sample_map_fst : e.sample.map Prod.fst = e.P := by
  unfold sample
  rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
  have hm (σ : V → Bool) :
      ((e.P.withDensity fun ω ↦ ENNReal.ofReal ((e.w ω).prob σ)).map
        (fun ω ↦ (ω, σ))).map Prod.fst =
        e.P.withDensity fun ω ↦ ENNReal.ofReal ((e.w ω).prob σ) := by
    have h : Measurable fun ω : e.Ω ↦ (ω, σ) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst h]
    exact Measure.map_id
  simp_rw [hm]
  have h : (∑' σ : V → Bool, fun ω ↦ ENNReal.ofReal ((e.w ω).prob σ)) =
      (1 : e.Ω → ℝ≥0∞) := by
    rw [tsum_fintype]
    funext ω
    rw [Finset.sum_apply, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (e.w ω).prob_nonneg _),
      Weight.sum_prob, ENNReal.ofReal_one, Pi.one_apply]
  rw [← Measure.sum_fintype, ← withDensity_tsum fun σ ↦ (e.meas σ).ennreal_ofReal, h,
    withDensity_one]

instance : IsProbabilityMeasure e.sample := by
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure e.Ω ↦ μ Set.univ) e.sample_map_fst
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

/-- Integrating over the sampled spin is the same as taking the Gibbs mean
before integrating over disorder. -/
theorem integral_sample {f : e.Ω × (V → Bool) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂e.sample) = ∫ ω, (e.w ω).expect (fun σ ↦ f (ω, σ)) ∂e.P := by
  have hp (σ : V → Bool) : Measurable fun ω : e.Ω ↦ (ω, σ) :=
    measurable_id.prodMk measurable_const
  have hi (σ : V → Bool) : IsFiniteMeasure (e.P.withDensity fun ω ↦
      ENNReal.ofReal ((e.w ω).prob σ)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound
      (e.meas σ).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((e.w ω).prob_nonneg σ)]
        exact (e.w ω).prob_le_one σ)).2
  unfold sample
  rw [integral_finsetSum_measure fun σ _ ↦
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)]
  simp only [Weight.expect_prob]
  rw [integral_finsetSum _ fun σ _ ↦ ?_]
  · refine sum_congr rfl fun σ _ ↦ ?_
    rw [integral_map (hp σ).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (e.meas σ).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp only [ENNReal.toReal_ofReal ((e.w ω).prob_nonneg σ), smul_eq_mul])
  · refine .of_bound ((e.meas σ).mul (hf.comp (hp σ))).aestronglyMeasurable C
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((e.w ω).prob_nonneg σ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((e.w ω).prob_le_one σ)).trans (hC _)

end Ensemble

/-- Build the terminal score data for a block of the product-disorder Gibbs model.
Inactive ordered entries are ignored by the score. In the physical model they can
be padded by point masses with exponent coefficient zero. -/
def productGibbs_edgeData {V : Type} [Fintype V] [DecidableEq V]
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    (ρ ν : V × V → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (θ : V × V → ℝ) (A : Finset V)
    (active : ↥A → ↥A → Prop) (hasymm : ∀ i j, active i j → ¬active j i)
    (htotal : ∀ i j, i ≠ j → active i j ∨ active j i)
    {p K c a : ℝ} (hp : 0 < p) (hK : 0 < K) (hc : 0 < c)
    (hθ : ∀ i j, active i j → 0 ≤ θ (i, j))
    (hdom : ∀ i j, active i j → ENNReal.ofReal p • ν (i, j) ≤ ρ (i, j))
    (hb : ∀ i j, active i j → ∀ᵐ x ∂ν (i, j), x ∈ Set.Icc (-K) K)
    (hv : ∀ i j, active i j → c ^ 2 ≤ variance id (ν (i, j)))
    (ha : ∀ i j, active i j →
      a ≤ responseConstant (p * c ^ 2 / (16 * K ^ 2)) (c / 2) * min 1 (θ (i, j))) :
    EdgeData (productGibbsEnsemble Q W hW ρ id θ).law A a := by
  let e := productGibbsEnsemble Q W hW ρ id θ
  let index (j : ↥A × ↥A) : V × V := (j.1, j.2)
  have hinj : Function.Injective index := fun _ _ h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let X (j : ↥A × ↥A) (x : e.Ω × (V → Bool)) := x.1.2 (index j)
  have hX (j) : Measurable (X j) :=
    ((measurable_pi_apply (index j)).comp measurable_snd).comp measurable_fst
  have hmap : MeasurePreserving (fun x : e.Ω × (V → Bool) ↦ x.1.2) e.sample (Measure.pi ρ) :=
    (measurePreserving_snd (μ := Q) (ν := Measure.pi ρ)).comp
      ⟨measurable_fst, e.sample_map_fst⟩
  have hρ (j) : e.sample.map (X j) = ρ (index j) :=
    ((measurePreserving_eval ρ (index j)).comp hmap).map_eq
  have hind : iIndepFun X e.sample := by
    let Y (j : ↥A × ↥A) (x : V × V → ℝ) := x (index j)
    have hm (j) : Measurable (Y j) := measurable_pi_apply _
    have hi : iIndepFun Y (Measure.pi ρ) := by
      exact (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).precomp hinj
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hX j).aemeasurable).2 ?_
    calc
      _ = (Measure.pi ρ).map (fun x j ↦ Y j x) := by
        rw [← hmap.map_eq, Measure.map_map (Measurable.of_eval hm) hmap.measurable]
        rfl
      _ = _ := by
        rw [hi.map_fun_eq_pi_map fun j ↦ (hm j).aemeasurable]
        exact congrArg Measure.pi (funext fun j ↦
          (measurePreserving_eval ρ (index j)).map_eq.trans (hρ j).symm)
  refine {
    Ω := e.Ω × (V → Bool)
    P := e.sample
    prob := inferInstance
    σ ω i := ω.2 i
    σmeas i := (measurable_pi_apply i.val).comp measurable_snd
    X := X
    meas := hX
    indep := hind
    active := active
    asymm := hasymm
    total := htotal
    slice := ?_ }
  intro i j hij
  let s (σ : V → Bool) := Tilt.sign (σ i) * Tilt.sign (σ j)
  let f (x : e.Ω × (V → Bool)) := bondScore (ρ (i, j)) (X (i, j) x) * s x.2
  have hsign : Measurable Tilt.sign := measurable_of_finite _
  have hm (v : V) : Measurable fun x : e.Ω × (V → Bool) ↦ Tilt.sign (x.2 v) :=
    hsign.comp ((measurable_pi_apply v).comp measurable_snd)
  have hf : Measurable f :=
    ((bondScore_measurable _).comp (hX (i, j))).mul ((hm i.val).mul (hm j.val))
  have hC (x : e.Ω × (V → Bool)) : |f x| ≤ 1 := by
    have hsign (b : Bool) : |Tilt.sign b| = 1 := by cases b <;> norm_num [Tilt.sign]
    simpa only [f, s, abs_mul, hsign, mul_one] using bondScore_abs_le (ρ (i, j)) (X (i, j) x)
  have hDf (x : Pair V) : (Tilt.sign (x.1 i) * Tilt.sign (x.2 i)) *
      (Tilt.sign (x.1 j) * Tilt.sign (x.2 j)) = s x.1 * s x.2 := by unfold s; ring
  simp only [hρ, index, hDf]
  change EdgeSlice (ρ (i, j)) a (1 - e.law.expect (fun x ↦ s x.1 * s x.2)) (∫ x, f x ∂e.sample)
  rw [e.integral_sample hf hC]
  simp only [f, X, index, Weight.expect_mul]
  exact productGibbs_edgeSlice Q W hW ρ id θ (i, j) (ν (i, j)) hp hK hc (hθ i j hij)
    (hdom i j hij) (hb i j hij) (hv i j hij) (ha i j hij)

/-- The terminal input to the metric reduction holds for the product-disorder
ensemble with a lower decay bound and uniformly spread bounded components.
`edge_coefficient` supplies `ha` uniformly in the model and the temperature. -/
theorem productGibbs_terminal {V : Type} [Fintype V] [DecidableEq V] [MetricSpace V]
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    (ρ ν : V × V → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (θ : V × V → ℝ)
    (active : V → V → Prop) (hasymm : ∀ i j, active i j → ¬active j i)
    (htotal : ∀ i j, i ≠ j → active i j ∨ active j i)
    {d H α β k p K c a : ℝ} (hd : 0 < d) (hH : 1 ≤ H) (hα : 0 ≤ α) (hβ : 0 < β)
    (hk : 0 < k) (hp : 0 < p) (hK : 0 < K) (hc : 0 < c)
    (hθ : ∀ i j, active i j → β * k * dist i j ^ (-α / 2) ≤ θ (i, j))
    (hdom : ∀ i j, active i j → ENNReal.ofReal p • ν (i, j) ≤ ρ (i, j))
    (hb : ∀ i j, active i j → ∀ᵐ x ∂ν (i, j), x ∈ Set.Icc (-K) K)
    (hv : ∀ i j, active i j → c ^ 2 ≤ variance id (ν (i, j)))
    (ha : ∀ x b : ℝ, k * (H + 4) ^ (-α / 2) * Real.exp (-x) ≤ b →
      a / (1 + Real.exp x) ≤ responseConstant (p * c ^ 2 / (16 * K ^ 2)) (c / 2) * min 1 b) :
    ∀ (t : ℝ) (A : Finset V), Narrow A ((H + 4) * Real.exp (t / d)) →
      Nonempty (EdgeData (productGibbsEnsemble Q W hW ρ id θ).law A
        (a / (1 + Real.exp (α / (2 * d) * t - Real.log β)))) := by
  intro t A hA
  refine ⟨productGibbs_edgeData Q W hW ρ ν θ A
    (fun i j ↦ active i j) (fun i j h ↦ hasymm i j h)
    (fun i j hij ↦ htotal i j (fun h ↦ hij (Subtype.ext h))) hp hK hc ?_ ?_ ?_ ?_ ?_⟩
  · intro i j hij
    exact (by positivity : 0 ≤ β * k * dist i.val j.val ^ (-α / 2)).trans (hθ i j hij)
  · exact fun i j h ↦ hdom i j h
  · exact fun i j h ↦ hb i j h
  · exact fun i j h ↦ hv i j h
  · intro i j hij
    have hn : i.val ≠ j.val := by
      intro he
      exact hasymm i j hij (by simpa only [he] using hij)
    apply ha
    simpa only [neg_sub] using
      narrow_coefficient hd (by linarith : 0 < H + 4) hα hβ hk.le (dist_pos.mpr hn)
        (hA i i.property j j.property) (hθ i j hij)

end StatMech.SpinGlass.PowerLaw.Metric
