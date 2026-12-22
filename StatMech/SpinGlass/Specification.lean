module

public import StatMech.SpinGlass.Pins
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The Gibbs specification of the joint law

The conditional probabilities of spin patterns determine the conditional law in each finite set.
Equivalently, resampling the spins of a finite set at fixed couplings leaves every expectation
unchanged. It is enough to test this on bounded continuous functions, which makes the condition
stable under weak limits even though the couplings are unbounded.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open scoped BoundedContinuousFunction
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

omit [AddCommGroup ι] [DecidableEq ι] in
theorem exterior_le (D Λ : Finset ι) :
    exterior D Λ ≤ (inferInstance : MeasurableSpace (Config D)) :=
  sup_le_sup le_rfl (MeasurableSpace.comap_mono cylinderEvents_le_pi)

/-- Overwrite the spins in `Λ`. -/
def overwrite (Λ : Finset ι) (a : ↥Λ → Bool) (ω : Config D) : Config D :=
  (ω.1, updateFinset ω.2 Λ a)

omit [AddCommGroup ι] in
theorem measurable_overwrite (Λ : Finset ι) (a : ↥Λ → Bool) :
    Measurable[exterior D Λ] (overwrite (D := D) Λ a) := by
  let : MeasurableSpace (ι → Bool) := Gibbs.exterior Bool Λ
  refine Measurable.prodMk (@measurable_fst _ _ MeasurableSpace.pi (Gibbs.exterior Bool Λ)) ?_
  exact (Gibbs.measurable_update_exterior Λ a).comp
    (@measurable_snd _ _ MeasurableSpace.pi (Gibbs.exterior Bool Λ))

omit [AddCommGroup ι] in
theorem continuous_update (Λ : Finset ι) (a : ↥Λ → Bool) :
    Continuous fun σ : ι → Bool ↦ updateFinset σ Λ a := by
  refine continuous_pi fun x ↦ ?_
  by_cases hx : x ∈ Λ
  · simp only [updateFinset, dite_eq_left hx]
    exact continuous_const
  · simp only [updateFinset, dite_eq_right hx]
    exact continuous_apply x

omit [AddCommGroup ι] in
theorem continuous_overwrite (Λ : Finset ι) (a : ↥Λ → Bool) :
    Continuous (overwrite (D := D) Λ a) :=
  continuous_fst.prodMk ((continuous_update Λ a).comp continuous_snd)

omit [AddCommGroup ι] in
/-- Every event known before sampling in `Λ` is unchanged when the spins in `Λ` are overwritten. -/
theorem exterior_le_comap (Λ : Finset ι) (a : ↥Λ → Bool) : exterior D Λ ≤
    MeasurableSpace.comap (overwrite (D := D) Λ a) inferInstance := by
  refine sup_le ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    refine ⟨Prod.snd ⁻¹' B, measurable_snd (cylinderEvents_le_pi _ hB), ?_⟩
    ext ω
    exact Gibbs.update_mem_exterior hB a ω.2

theorem outer_disjoint {Λ : Finset ι} {x : ι} (h : x ∈ outer D Λ) : x ∉ Λ := (mem_sdiff.mp h).2

theorem weights_overwrite (β : ℝ) (Λ : Finset ι) (a : ↥Λ → Bool) (ω : Config D) :
    (model (overwrite Λ a ω).1).weights β Λ (overwrite Λ a ω).2 =
      (model ω.1).weights β Λ ω.2 :=
  weights_congr _ β fun x hx ↦ by simp [overwrite, updateFinset, outer_disjoint hx]

/-- Resampling the spins in `Λ` at fixed couplings. -/
def resampled (β : ℝ) (Λ : Finset ι) (g : Config D → ℝ) (ω : Config D) : ℝ :=
  pinned β Λ g ω.1 ω.2

theorem resampled_eq (β : ℝ) (Λ : Finset ι) (g : Config D → ℝ) (ω : Config D) :
    resampled β Λ g ω =
      ∑ a, ((model ω.1).weights β Λ ω.2).prob a * g (overwrite Λ a ω) := pinned_eq _ _ _ _ _

theorem abs_resampled_le {β : ℝ} {Λ : Finset ι} {g : Config D → ℝ} {C : ℝ} (h : ∀ ω, |g ω| ≤ C)
    (ω : Config D) : |resampled β Λ g ω| ≤ C := abs_pinned_le h

theorem continuous_resampled (β : ℝ) (Λ : Finset ι) {g : Config D → ℝ} (hg : Continuous g) :
    Continuous (resampled β Λ g) := by
  simp only [funext (resampled_eq β Λ g)]
  exact continuous_finsetSum _ fun a _ ↦
    (continuous_prob β Λ a).mul (hg.comp (continuous_overwrite Λ a))

omit [AddCommGroup ι] in
theorem overwrite_self (Λ : Finset ι) (ω : Config D) : overwrite Λ (Λ.restrict ω.2) ω = ω := by
  refine Prod.ext rfl (funext fun x ↦ ?_)
  simp [overwrite]

/-- The event that the spins in `Λ` form the pattern `a`. -/
abbrev pattern (D : Finset ι) (Λ : Finset ι) (a : ↥Λ → Bool) : Set (Config D) :=
  {ω | Λ.restrict ω.2 = a}

omit [AddCommGroup ι] [DecidableEq ι] in
theorem isClopen_pattern (Λ : Finset ι) (a : ↥Λ → Bool) : IsClopen (pattern D Λ a) :=
  (isClopen_discrete {a}).preimage (Λ.continuous_restrict.comp continuous_snd)

omit [AddCommGroup ι] in
theorem restrict_overwrite (Λ : Finset ι) (a b : ↥Λ → Bool) (ω : Config D) :
    overwrite Λ b ω ∈ pattern D Λ a ↔ b = a := by
  have : Λ.restrict (updateFinset ω.2 Λ b) = b := by
    funext x
    simp [updateFinset]
  change Λ.restrict (updateFinset ω.2 Λ b) = a ↔ _
  rw [this]

variable [Countable ι]

omit [AddCommGroup ι] [DecidableEq ι] in
theorem measurableSet_pattern (Λ : Finset ι) (a : ↥Λ → Bool) : MeasurableSet (pattern D Λ a) :=
  (isClopen_pattern Λ a).isOpen.measurableSet

variable {γ : Measure ℝ} [IsProbabilityMeasure γ] {β : ℝ} {ν : Measure (Config D)}

theorem measurable_prob_exterior (β : ℝ) (Λ : Finset ι) (a : ↥Λ → Bool) :
    Measurable[exterior D Λ] fun ω : Config D ↦ ((model ω.1).weights β Λ ω.2).prob a := by
  have h := (continuous_prob (D := D) β Λ a).measurable.comp (measurable_overwrite (D := D) Λ a)
  refine Eq.mp ?_ h
  congr 1
  funext ω
  rw [comp_apply, weights_overwrite]

/-- **Resampling invariance.** Under the Gibbs specification, drawing the spins in `Λ` again from
the Gibbs law at the same couplings and exterior spins does not change any expectation. -/
theorem IsGibbs.integral_resampled [IsProbabilityMeasure ν] (h : IsGibbs γ β ν) (Λ : Finset ι)
    {g : Config D → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, resampled β Λ g ω ∂ν = ∫ ω, g ω ∂ν := by
  have hle := exterior_le D Λ
  have hm (a : ↥Λ → Bool) : Measurable[exterior D Λ] fun ω : Config D ↦ g (overwrite Λ a ω) :=
    hg.comp (measurable_overwrite Λ a)
  have hind (a : ↥Λ → Bool) : Integrable ((pattern D Λ a).indicator (1 : Config D → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_pattern Λ a)
  have hbdd (a : ↥Λ → Bool) : Integrable ((pattern D Λ a).indicator (1 : Config D → ℝ) *
      fun ω ↦ g (overwrite Λ a ω)) ν :=
    (hind a).mul_bdd (c := C) ((hm a).mono hle le_rfl).aestronglyMeasurable
      (.of_forall fun ω ↦ hC _)
  have hsplit (ω : Config D) :
      g ω = ∑ a, ((pattern D Λ a).indicator (1 : Config D → ℝ) *
        fun ω ↦ g (overwrite Λ a ω)) ω := by
    rw [Finset.sum_eq_single (Λ.restrict ω.2)]
    · simp [Set.indicator, overwrite_self]
    · intro b _ hb
      simp [Set.indicator, hb.symm]
    · simp
  have hint (a : ↥Λ → Bool) : ∫ ω, ((model ω.1).weights β Λ ω.2).prob a * g (overwrite Λ a ω) ∂ν =
      ∫ ω, ((pattern D Λ a).indicator (1 : Config D → ℝ) * fun ω ↦ g (overwrite Λ a ω)) ω ∂ν := by
    rw [← integral_condExp hle (f := (pattern D Λ a).indicator (1 : Config D → ℝ) * _)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (hm a).stronglyMeasurable (hbdd a)
      (hind a), h.conditional Λ a] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
  have hi (a : ↥Λ → Bool) :
      Integrable (fun ω ↦ ((model ω.1).weights β Λ ω.2).prob a * g (overwrite Λ a ω)) ν := by
    refine .of_bound ((continuous_prob β Λ a).measurable.mul
      ((hm a).mono hle le_rfl)).aestronglyMeasurable C (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Weight.prob_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prob_le_one _ _)).trans (hC _)
  simp only [resampled_eq]
  rw [integral_finsetSum _ fun a _ ↦ hi a, sum_congr rfl fun a _ ↦ hint a,
    ← integral_finsetSum _ fun a _ ↦ hbdd a]
  exact integral_congr_ae (.of_forall fun ω ↦ (hsplit ω).symm)

/-- Bounded continuous tests suffice for the Gibbs specification. -/
theorem IsGibbs.of_integral [IsProbabilityMeasure ν]
    (hd : ν.map Prod.fst = disorder D γ)
    (h : ∀ (Λ : Finset ι) (g : Config D →ᵇ ℝ), ∫ ω, resampled β Λ g ω ∂ν = ∫ ω, g ω ∂ν) :
    IsGibbs γ β ν where
  marginal := hd
  conditional Λ a := by
    have hle := exterior_le D Λ
    set P := fun ω : Config D ↦ ((model ω.1).weights β Λ ω.2).prob a
    have hP0 (ω : Config D) : 0 ≤ P ω := Weight.prob_nonneg _ _
    have hPm : Measurable P := (continuous_prob β Λ a).measurable
    have hPi : Integrable P ν := .of_bound hPm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hP0 ω)]
      exact prob_le_one _ _)
    have hA := measurableSet_pattern (D := D) Λ a
    -- the two finite measures to compare on exterior events
    let e : Config D → Config D := overwrite Λ fun _ ↦ false
    have he : Measurable e := (continuous_overwrite Λ _).measurable
    let μ₁ := (ν.restrict (pattern D Λ a)).map e
    let μ₂ := (ν.withDensity fun ω ↦ ENNReal.ofReal (P ω)).map e
    have : IsFiniteMeasure (ν.withDensity fun ω ↦ ENNReal.ofReal (P ω)) :=
      isFiniteMeasure_withDensity_ofReal hPi.2
    have heq : μ₁ = μ₂ := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
      have hge : Continuous fun ω ↦ g (e ω) := g.continuous.comp (continuous_overwrite Λ _)
      rw [integral_map he.aemeasurable g.continuous.aestronglyMeasurable,
        integral_map he.aemeasurable g.continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hPm.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator hA]
      have hc : Continuous ((pattern D Λ a).indicator fun ω ↦ g (e ω)) :=
        (isClopen_pattern Λ a).continuous_indicator hge
      have hb (ω : Config D) : ‖(pattern D Λ a).indicator (fun ω ↦ g (e ω)) ω‖ ≤ ‖g‖ := by
        rw [Set.indicator]
        split
        · exact g.norm_coe_le_norm _
        · simp
      have h1 := h Λ (BoundedContinuousFunction.ofNormedAddCommGroup _ hc ‖g‖ hb)
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
      rw [← h1]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      beta_reduce
      rw [resampled_eq, Finset.sum_eq_single a, Set.indicator_of_mem
        ((restrict_overwrite Λ a a ω).mpr rfl), smul_eq_mul, ENNReal.toReal_ofReal (hP0 ω)]
      · congr 2
        refine Prod.ext rfl (funext fun x ↦ ?_)
        by_cases hx : x ∈ Λ <;> simp [e, overwrite, updateFinset, hx]
      · intro b _ hb
        rw [Set.indicator_of_notMem fun hb' ↦ hb ((restrict_overwrite Λ a b ω).mp hb'), mul_zero]
      · simp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle
      ((integrable_const (1 : ℝ)).indicator hA) (fun _ _ _ ↦ hPi.integrableOn) ?_
      (measurable_prob_exterior β Λ a).aestronglyMeasurable).symm
    intro s hs _
    obtain ⟨C, hC, rfl⟩ := exterior_le_comap (D := D) Λ (fun _ ↦ false) s hs
    have h2 := congrArg (fun μ : Measure (Config D) ↦ (μ C).toReal) heq
    simp only [μ₁, μ₂] at h2
    rw [Measure.map_apply he hC, Measure.map_apply he hC, Measure.restrict_apply (he hC),
      withDensity_apply _ (he hC), ← integral_eq_lintegral_of_nonneg_ae (.of_forall hP0)
        hPm.aestronglyMeasurable] at h2
    refine h2.symm.trans ?_
    change ν.real _ = ∫ ω in e ⁻¹' C, _ ∂ν
    rw [setIntegral_indicator hA]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]

/-- The specification by conditional probabilities agrees with invariance under resampling. -/
theorem isGibbs_iff_integral [IsProbabilityMeasure ν] :
    IsGibbs γ β ν ↔ ν.map Prod.fst = disorder D γ ∧
      ∀ (Λ : Finset ι) (g : Config D →ᵇ ℝ), ∫ ω, resampled β Λ g ω ∂ν = ∫ ω, g ω ∂ν :=
  ⟨fun h ↦ ⟨h.marginal, fun Λ g ↦ h.integral_resampled Λ g.continuous.measurable
    (C := ‖g‖) g.norm_coe_le_norm⟩, fun h ↦ .of_integral h.1 h.2⟩

end StatMech.SpinGlass
