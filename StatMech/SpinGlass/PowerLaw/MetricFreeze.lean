module

public import StatMech.SpinGlass.PowerLaw.BondReplacement
public import StatMech.SpinGlass.PowerLaw.MetricChain
public import StatMech.SpinGlass.PowerLaw.MetricEdge
public import StatMech.SpinGlass.PowerLaw.MetricKernel

/-! Freezing an edge in a finite Gibbs prior, including priors with missing spin states. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory

namespace StatMech.SpinGlass.PowerLaw.Metric

variable {S : Type*} [Fintype S]

/-- Combine the masses of states of each spin-product sign before exposing the bond. -/
def frozenPrior (w : Weight S) (s : S → ℝ) : BondPrior where
  plus := ∑ i ∈ univ.filter (fun i ↦ s i = 1), w.mass i
  minus := ∑ i ∈ univ.filter (fun i ↦ s i ≠ 1), w.mass i
  plus_nonneg := sum_nonneg fun i _ ↦ w.nonneg i
  minus_nonneg := sum_nonneg fun i _ ↦ w.nonneg i
  total_pos := by rw [sum_filter_add_sum_filter_not]; exact w.pos

private theorem frozenPrior_sum (w : Weight S) (s : S → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (f : ℝ → ℝ) :
    (∑ i, w.mass i * f (s i)) = (frozenPrior w s).plus * f 1 +
      (frozenPrior w s).minus * f (-1) := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun i ↦ s i = 1), frozenPrior, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  · exact sum_congr rfl fun i hi ↦ by rw [(hs i).resolve_left (mem_filter.mp hi).2]

/-- The two-sign formula for the conditional spin product, without dividing by either
of the two frozen masses. -/
theorem bondTilt_expect_sign (w : Weight S) (s : S → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x : ℝ) :
    (bondTilt w s x).expect s = (frozenPrior w s).mean x := by
  let p := frozenPrior w s
  have hd : (bondTilt w s x).total = p.plus * Real.exp x + p.minus * Real.exp (-x) := by
    simpa [Weight.total, bondTilt, p] using frozenPrior_sum w s hs (fun r ↦ Real.exp (x * r))
  have hn : (∑ i, (bondTilt w s x).mass i * s i) =
      p.plus * Real.exp x - p.minus * Real.exp (-x) := by
    simpa [bondTilt, p, mul_assoc, sub_eq_add_neg] using
      frozenPrior_sum w s hs (fun r ↦ Real.exp (x * r) * r)
  simp only [Weight.expect, smul_eq_mul, inv_mul_eq_div, hd, hn]
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he' : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = ((p.plus * Real.exp x - p.minus * Real.exp (-x)) * Real.exp x) /
        ((p.plus * Real.exp x + p.minus * Real.exp (-x)) * Real.exp x) :=
      (mul_div_mul_right _ _ (Real.exp_pos x).ne').symm
    _ = p.mean x := by simp only [BondPrior.mean, add_mul, sub_mul, mul_assoc, he, he', mul_one]

/-- The selected edge contributes once to the energy of the full model. -/
theorem gibbsEnsemble_freeze {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    {E : Type*} [Fintype E] [DecidableEq E] (ends : E → V × V) (θ : E → ℝ)
    (X : E → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (e : E) (ω : Ω) :
    (gibbsEnsemble P W hW ends θ X hX).w ω =
      bondTilt (tilted (W ω) fun σ ↦ ∑ i ∈ univ.erase e, θ i * X i ω *
        (Tilt.sign (σ (ends i).1) * Tilt.sign (σ (ends i).2)))
        (fun σ ↦ Tilt.sign (σ (ends e).1) * Tilt.sign (σ (ends e).2)) (θ e * X e ω) := by
  apply Weight.ext
  funext σ
  simp only [gibbsEnsemble, tilted, bondTilt, mul_assoc, ← Real.exp_add]
  rw [sum_erase_add _ _ (mem_univ e)]

private theorem pairMean_mul_self (w : Weight S) (f : S → ℝ) :
    ReplicaVariance.pairMean w (fun s t ↦ f s * f t) = (w.expect f) ^ 2 := by
  simp only [ReplicaVariance.pairMean, Weight.expect_mul]
  simp_rw [mul_comm (f _) (w.expect f), Weight.expect_mul, pow_two]

/-- Construct the scalar slice for a Gibbs weight on a residual-disorder × bond space.
The rank statistic uses a single conditional Gibbs expectation and the defect uses the
product of two independent replicas at the same disorder. -/
def edgeSlice_of_tilt {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ρ ν : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (w : Ω → Weight S) (hw : ∀ i, Measurable fun ω ↦ (w ω).mass i)
    (s : S → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {p K c θ a : ℝ} (hp : 0 < p) (hK : 0 < K) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hdom : ENNReal.ofReal p • ν ≤ ρ) (hb : ∀ᵐ x ∂ν, x ∈ Set.Icc (-K) K)
    (hv : c ^ 2 ≤ variance id ν)
    (ha : a ≤ responseConstant (p * c ^ 2 / (16 * K ^ 2)) (c / 2) * min 1 θ) :
    EdgeSlice ρ a
      (∫ z, 1 - ReplicaVariance.pairMean (bondTilt (w z.1) s (θ * z.2))
        (fun i j ↦ s i * s j) ∂Q.prod ρ)
      (∫ z, bondScore ρ z.2 * (bondTilt (w z.1) s (θ * z.2)).expect s ∂Q.prod ρ) where
  Ξ := Ω
  Q := Q
  prob := inferInstance
  w ω := frozenPrior (w ω) s
  plus := measurable_sum _ fun i _ ↦ hw i
  minus := measurable_sum _ fun i _ ↦ hw i
  ν := ν
  component := inferInstance
  p := p
  M := K
  s := c
  θ := θ
  hp := hp
  hM := hK
  hs := hc
  hθ := hθ
  dominated := hdom
  bounded := hb
  spread := hv
  scale := ha
  defect := by simp only [pairMean_mul_self, bondTilt_expect_sign _ s hs]
  rank := by simp only [bondTilt_expect_sign _ s hs]

/-- A measure-preserving freeze of an ensemble gives the actual annealed defect
and rank expectation for one spin product. -/
def edgeSlice_of_freeze {V : Type} [Fintype V] [DecidableEq V] (e : Ensemble V)
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ρ ν : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (split : e.Ω → Ω × ℝ) (hP : MeasurePreserving split e.P (Q.prod ρ))
    (w : Ω → Weight (V → Bool)) (hw : ∀ σ, Measurable fun ω ↦ (w ω).mass σ)
    (s : (V → Bool) → ℝ) (hs : ∀ σ, s σ = 1 ∨ s σ = -1)
    {p K c θ a : ℝ} (hp : 0 < p) (hK : 0 < K) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hdom : ENNReal.ofReal p • ν ≤ ρ) (hb : ∀ᵐ x ∂ν, x ∈ Set.Icc (-K) K)
    (hv : c ^ 2 ≤ variance id ν)
    (ha : a ≤ responseConstant (p * c ^ 2 / (16 * K ^ 2)) (c / 2) * min 1 θ)
    (hfreeze : ∀ ω, e.w ω = bondTilt (w (split ω).1) s (θ * (split ω).2)) :
    EdgeSlice ρ a (1 - e.law.expect (fun x ↦ s x.1 * s x.2))
      (∫ ω, bondScore ρ (split ω).2 * (e.w ω).expect s ∂e.P) := by
  let g (z : Ω × ℝ) := bondTilt (w z.1) s (θ * z.2)
  have hg (σ) : Measurable fun z ↦ (g z).mass σ :=
    ((hw σ).comp measurable_fst).mul (by fun_prop : Measurable fun z : Ω × ℝ ↦
      Real.exp (θ * z.2 * s σ))
  let F (σ τ : V → Bool) := s σ * s τ
  have hF (σ τ : V → Bool) : |F σ τ| ≤ 1 := by
    rcases hs σ with hσ | hσ <;> rcases hs τ with hτ | hτ <;> simp [F, hσ, hτ]
  have hD : 1 - e.law.expect (fun x ↦ s x.1 * s x.2) =
      ∫ z, 1 - ReplicaVariance.pairMean (g z) F ∂Q.prod ρ := by
    have hi : Integrable (fun z ↦ ReplicaVariance.pairMean (g z) F) (Q.prod ρ) :=
      integrable_pairMean _ hg hF
    have hi' : AEStronglyMeasurable (fun z ↦ ReplicaVariance.pairMean (g z) F) (e.P.map split) := by
      rw [hP.map_eq]
      exact hi.aestronglyMeasurable
    have hone : (∫ _ : Ω × ℝ, (1 : ℝ) ∂Q.prod ρ) = 1 := by simp
    rw [e.expectation, integral_sub (integrable_const _) hi, hone]
    simp only [hfreeze]
    change 1 - (∫ ω, ReplicaVariance.pairMean (g (split ω)) F ∂e.P) = _
    rw [← integral_map hP.measurable.aemeasurable hi', hP.map_eq]
  have hR : (∫ ω, bondScore ρ (split ω).2 * (e.w ω).expect s ∂e.P) =
      ∫ z, bondScore ρ z.2 * (g z).expect s ∂Q.prod ρ := by
    have ht : Measurable fun z ↦ (g z).total := measurable_sum _ fun i _ ↦ hg i
    have hm : Measurable fun z ↦ (g z).expect s := by
      simp only [Weight.expect_prob]
      exact measurable_sum _ fun i _ ↦ (ht.inv.mul (hg i)).mul_const (s i)
    have he : Measurable fun z : Ω × ℝ ↦ bondScore ρ z.2 * (g z).expect s :=
      ((bondScore_measurable ρ).comp measurable_snd).mul hm
    rw [← hP.map_eq, integral_map hP.measurable.aemeasurable he.aestronglyMeasurable]
    simp only [g, hfreeze]
  rw [hD, hR]
  exact edgeSlice_of_tilt Q ρ ν w hw s hs hp hK hc hθ hdom hb hv ha

/-- The finite Gibbs ensemble with independent disorder coordinates and a separate
random spin prior. The bond index and the endpoint map fix the energy convention. -/
def productGibbsEnsemble {V : Type} [Fintype V] [DecidableEq V]
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    {E : Type} [Fintype E] (ρ : E → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    (ends : E → V × V) (θ : E → ℝ) : Ensemble V :=
  gibbsEnsemble (Q.prod (Measure.pi ρ)) (W ∘ Prod.fst) (fun σ ↦ (hW σ).comp measurable_fst)
    ends θ (fun i x ↦ x.2 i) (fun i ↦ (measurable_pi_apply i).comp measurable_snd)

/-- Separate a selected coordinate from the product law of the other bonds and prior. -/
theorem measurePreserving_freeze {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {E : Type} [Fintype E] [DecidableEq E]
    (ρ : E → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] (j : E) :
    MeasurePreserving
      (fun x : Ω × (E → ℝ) ↦ ((x.1, fun i : {i // i ≠ j} ↦ x.2 i), x.2 j))
      (Q.prod (Measure.pi ρ))
      ((Q.prod (Measure.pi fun i : {i // i ≠ j} ↦ ρ i)).prod (ρ j)) := by
  let e : {i : E // ¬i ≠ j} := ⟨j, by simp⟩
  let : Unique {i : E // ¬i ≠ j} :=
    ⟨⟨e⟩, fun i ↦ Subtype.ext (not_ne_iff.mp i.property)⟩
  let R := Measure.pi fun i : {i // i ≠ j} ↦ ρ i
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E ↦ ℝ) (· ≠ j)
  let e₂ := (MeasurableEquiv.refl ({i : E // i ≠ j} → ℝ)).prodCongr
    (MeasurableEquiv.piUnique (fun _ : {i : E // ¬i ≠ j} ↦ ℝ))
  let e₃ := (MeasurableEquiv.refl Ω).prodCongr (e₁.trans e₂)
  have hm : MeasurePreserving e₁ (Measure.pi ρ)
      (R.prod (Measure.pi fun i : {i : E // ¬i ≠ j} ↦ ρ i.val)) :=
    measurePreserving_piEquivPiSubtypeProd ρ (· ≠ j)
  have hx : MeasurePreserving e₂
      (R.prod (Measure.pi fun i : {i : E // ¬i ≠ j} ↦ ρ i.val)) (R.prod (ρ j)) :=
    (MeasurePreserving.id R).prod
      (measurePreserving_piUnique (fun i : {i : E // ¬i ≠ j} ↦ ρ i.val))
  have hq : MeasurePreserving e₃ (Q.prod (Measure.pi ρ)) (Q.prod (R.prod (ρ j))) :=
    (MeasurePreserving.id Q).prod (hm.trans hx)
  exact hq.trans ((measurePreserving_prodAssoc Q R (ρ j)).symm MeasurableEquiv.prodAssoc)

/-- The scalar edge slice of the independent-bond Gibbs model, with the selected
coordinate removed from the residual prior. -/
def productGibbs_edgeSlice {V : Type} [Fintype V] [DecidableEq V]
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : E → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)]
    (ends : E → V × V) (θ : E → ℝ) (j : E) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {p K c a : ℝ} (hp : 0 < p) (hK : 0 < K) (hc : 0 < c) (hθ : 0 ≤ θ j)
    (hdom : ENNReal.ofReal p • ν ≤ ρ j) (hb : ∀ᵐ x ∂ν, x ∈ Set.Icc (-K) K)
    (hv : c ^ 2 ≤ variance id ν)
    (ha : a ≤ responseConstant (p * c ^ 2 / (16 * K ^ 2)) (c / 2) * min 1 (θ j)) :
    let s := fun σ : V → Bool ↦ Tilt.sign (σ (ends j).1) * Tilt.sign (σ (ends j).2)
    let e := productGibbsEnsemble Q W hW ρ ends θ
    EdgeSlice (ρ j) a (1 - e.law.expect (fun x ↦ s x.1 * s x.2))
      (∫ x, bondScore (ρ j) (x.2 j) * (e.w x).expect s ∂e.P) := by
  intro s e
  let R := Measure.pi fun i : {i // i ≠ j} ↦ ρ i
  let split (x : Ω × (E → ℝ)) := ((x.1, fun i : {i // i ≠ j} ↦ x.2 i), x.2 j)
  let w (x : Ω × ({i : E // i ≠ j} → ℝ)) := tilted (W x.1) fun σ ↦
    ∑ i : {i : E // i ≠ j},
      θ i * x.2 i * (Tilt.sign (σ (ends i).1) * Tilt.sign (σ (ends i).2))
  have hw (σ : V → Bool) : Measurable fun x ↦ (w x).mass σ := by
    have h : Measurable fun x : Ω × ({i : E // i ≠ j} → ℝ) ↦ (W x.1).mass σ :=
      (hW σ).comp measurable_fst
    simp only [w, tilted]
    fun_prop
  have hs (σ : V → Bool) : s σ = 1 ∨ s σ = -1 := by
    unfold s
    cases σ (ends j).1 <;> cases σ (ends j).2 <;> norm_num [Tilt.sign]
  refine edgeSlice_of_freeze e (Q.prod R) (ρ j) ν split (measurePreserving_freeze Q ρ j)
    w hw s hs hp hK hc hθ hdom hb hv ha ?_
  intro x
  change Ω × (E → ℝ) at x
  apply Weight.ext
  funext σ
  simp only [e, productGibbsEnsemble, gibbsEnsemble, w, split, tilted, bondTilt, Function.comp_apply,
    mul_assoc, ← Real.exp_add, s]
  let F (i : E) := θ i * (x.2 i * (Tilt.sign (σ (ends i).1) * Tilt.sign (σ (ends i).2)))
  change _ * Real.exp (∑ i, F i) = _ * Real.exp ((∑ i : {i : E // i ≠ j}, F i) + F j)
  rw [← sum_subtype (univ.erase j) (fun i ↦ by simp) F, sum_erase_add _ _ (mem_univ j)]

end StatMech.SpinGlass.PowerLaw.Metric
