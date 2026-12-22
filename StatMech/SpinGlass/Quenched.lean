module

public import StatMech.SpinGlass.Main
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Random Gibbs measures and the joint law

A joint law of the couplings and one spin configuration is the same as the law of the couplings
together with a conditional law of the spins for almost every realization. The joint law satisfies
the Gibbs specification exactly when the conditional law at almost every `J` is a Gibbs measure for
the couplings `J`. Uniqueness of the stationary joint law then says that two rules which assign a
Gibbs measure to every `J`, and which commute with translations, agree at almost every `J`.

A rule may be the average of a random choice between several Gibbs measures. So the result does not
exclude that many Gibbs measures exist at the same couplings.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
open scoped BoundedContinuousFunction
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] [Countable ι] {D : Finset ι}
  {γ : Measure ℝ} [IsProbabilityMeasure γ] {β : ℝ}

/-- The Gibbs measure that a rule assigns to the couplings `J`. -/
abbrev lawAt (κ : Kernel (ι × ↥D → ℝ) (ι → Bool)) [IsMarkovKernel κ] (J : ι × ↥D → ℝ) :
    ProbabilityMeasure (ι → Bool) := ⟨κ J, inferInstance⟩

omit [AddCommGroup ι] [DecidableEq ι] in
theorem integral_joint (κ : Kernel (ι × ↥D → ℝ) (ι → Bool)) [IsMarkovKernel κ]
    {g : Config D → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω ∂(disorder D γ ⊗ₘ κ) = ∫ J, ∫ σ, g (J, σ) ∂(κ J) ∂(disorder D γ) :=
  Measure.integral_compProd (Integrable.of_bound hg.aestronglyMeasurable C (.of_forall hC))

omit [AddCommGroup ι] [DecidableEq ι] in
private theorem continuous_integral {μ : ProbabilityMeasure (ι → Bool)} :
    Continuous fun f : C(ι → Bool, ℝ) ↦ ∫ σ, f σ ∂(μ : Measure (ι → Bool)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
  have hi (f : C(ι → Bool, ℝ)) : Integrable f (μ : Measure (ι → Bool)) :=
    .of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  rw [Real.dist_eq, ← integral_sub (hi f) (hi g), NNReal.coe_one, one_mul, dist_eq_norm]
  refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖)
    (.of_forall fun σ ↦ (f - g).norm_coe_le_norm σ)).trans_eq ?_
  rw [probReal_univ, mul_one]

omit [Countable ι] in
private theorem resample_dist (J : ι × ↥D → ℝ) (Λ : Finset ι) (f g : C(ι → Bool, ℝ))
    (σ : ι → Bool) :
    |(model J).resample β Λ f σ - (model J).resample β Λ g σ| ≤ ‖f - g‖ := by
  have h : (model J).resample β Λ f σ - (model J).resample β Λ g σ =
      pinned β Λ (fun ω ↦ (f - g) ω.2) J σ := by
    have h1 := pinned_eq β Λ (fun ω : Config D ↦ f ω.2) J σ
    have h2 := pinned_eq β Λ (fun ω : Config D ↦ g ω.2) J σ
    change pinned β Λ (fun ω : Config D ↦ f ω.2) J σ - pinned β Λ (fun ω : Config D ↦ g ω.2) J σ = _
    rw [h1, h2, pinned_eq, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by rw [← mul_sub]; rfl
  rw [h]
  exact abs_pinned_le fun ω ↦ (f - g).norm_coe_le_norm _

private theorem continuous_resample_integral (μ : ProbabilityMeasure (ι → Bool)) (J : ι × ↥D → ℝ)
    (Λ : Finset ι) : Continuous fun f : C(ι → Bool, ℝ) ↦
      ∫ σ, (model J).resample β Λ f σ ∂(μ : Measure (ι → Bool)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
  have hi (f : C(ι → Bool, ℝ)) :
      Integrable ((model J).resample β Λ f) (μ : Measure (ι → Bool)) :=
    .of_bound ((model J).continuous_resample β Λ f.continuous).aestronglyMeasurable ‖f‖
      (.of_forall fun σ ↦ abs_pinned_le (g := fun ω : Config D ↦ f ω.2) (J := J) (τ := σ)
        fun ω ↦ f.norm_coe_le_norm _)
  rw [Real.dist_eq, ← integral_sub (hi f) (hi g), NNReal.coe_one, one_mul, dist_eq_norm]
  have hd (σ : ι → Bool) :
      ‖(model J).resample β Λ f σ - (model J).resample β Λ g σ‖ ≤ ‖f - g‖ := by
    rw [Real.norm_eq_abs]
    exact resample_dist J Λ f g σ
  refine (norm_integral_le_of_norm_le_const (μ := (μ : Measure (ι → Bool)))
    (.of_forall hd)).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- **Agreement with Gibbs measures at fixed couplings.** The joint law with conditional spin laws
`κ J` satisfies the specification exactly when, for almost every `J`, the measure `κ J` satisfies
the DLR equations of the Ising interaction with couplings `J`. -/
theorem isGibbs_compProd_iff (κ : Kernel (ι × ↥D → ℝ) (ι → Bool)) [IsMarkovKernel κ] :
    IsGibbs γ β (disorder D γ ⊗ₘ κ) ↔
      ∀ᵐ J ∂(disorder D γ), (model J).IsDLR β (lawAt κ J) := by
  constructor
  · intro h
    have hone (Λ : Finset ι) (f : C(ι → Bool, ℝ)) : ∀ᵐ J ∂(disorder D γ),
        ∫ σ, (model J).resample β Λ f σ ∂(κ J) = ∫ σ, f σ ∂(κ J) := by
      let F : Config D → ℝ := fun ω ↦ f ω.2
      have hF : Continuous F := f.continuous.comp continuous_snd
      have hFb (ω : Config D) : |F ω| ≤ ‖f‖ := f.norm_coe_le_norm _
      have hR := continuous_resampled β Λ hF
      have hRb := abs_resampled_le (β := β) (Λ := Λ) hFb
      have i1 : Integrable (resampled β Λ F) (disorder D γ ⊗ₘ κ) :=
        .of_bound hR.aestronglyMeasurable ‖f‖ (.of_forall hRb)
      have i2 : Integrable F (disorder D γ ⊗ₘ κ) :=
        .of_bound hF.aestronglyMeasurable ‖f‖ (.of_forall hFb)
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1.integral_compProd
        i2.integral_compProd fun s hs _ ↦ ?_
      let G : Config D → ℝ := (Prod.fst ⁻¹' s).indicator F
      have hG : Measurable G := hF.measurable.indicator (measurable_fst hs)
      have hGb (ω : Config D) : |G ω| ≤ ‖f‖ := by
        simp only [G, Set.indicator]
        split
        · exact hFb ω
        · simp
      have hRG : resampled β Λ G = (Prod.fst ⁻¹' s).indicator (resampled β Λ F) := by
        funext ω
        by_cases hω : ω.1 ∈ s
        · rw [Set.indicator_of_mem (show ω ∈ Prod.fst ⁻¹' s from hω), resampled_eq, resampled_eq]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [show G (overwrite Λ a ω) = F (overwrite Λ a ω) from
            Set.indicator_of_mem (show overwrite Λ a ω ∈ Prod.fst ⁻¹' s from hω) F]
        · rw [Set.indicator_of_notMem (show ω ∉ Prod.fst ⁻¹' s from hω), resampled_eq]
          refine sum_eq_zero fun a _ ↦ ?_
          rw [show G (overwrite Λ a ω) = 0 from
            Set.indicator_of_notMem (show overwrite Λ a ω ∉ Prod.fst ⁻¹' s from hω) F, mul_zero]
      have hp : IsProbabilityMeasure (disorder D γ ⊗ₘ κ) := inferInstance
      have key := h.integral_resampled Λ hG hGb
      have hset (H : Config D → ℝ) (hH : Measurable H) (hHb : ∀ ω, |H ω| ≤ ‖f‖) :
          ∫ ω, (Prod.fst ⁻¹' s).indicator H ω ∂(disorder D γ ⊗ₘ κ) =
            ∫ J in s, ∫ σ, H (J, σ) ∂(κ J) ∂(disorder D γ) := by
        rw [integral_joint κ (hH.indicator (measurable_fst hs)) (C := ‖f‖) fun ω ↦ ?_,
          ← integral_indicator hs]
        · refine integral_congr_ae (.of_forall fun J ↦ ?_)
          by_cases hJ : J ∈ s <;> simp [Set.indicator, hJ]
        · simp only [Set.indicator]
          split
          · exact hHb ω
          · simp
      rw [hRG, hset _ hR.measurable hRb, hset F hF.measurable hFb] at key
      exact key
    have hall : ∀ᵐ J ∂(disorder D γ), ∀ (Λ : Finset ι) (n : ℕ),
        ∫ σ, (model J).resample β Λ (TopologicalSpace.denseSeq C(ι → Bool, ℝ) n) σ ∂(κ J) =
          ∫ σ, TopologicalSpace.denseSeq C(ι → Bool, ℝ) n σ ∂(κ J) :=
      ae_all_iff.mpr fun Λ ↦ ae_all_iff.mpr fun n ↦ hone Λ _
    filter_upwards [hall] with J hJ Λ f
    have hcl : IsClosed {f : C(ι → Bool, ℝ) |
        ∫ σ, (model J).resample β Λ f σ ∂(κ J) = ∫ σ, f σ ∂(κ J)} :=
      isClosed_eq (continuous_resample_integral (lawAt κ J) J Λ)
        (continuous_integral (μ := lawAt κ J))
    have hd := (TopologicalSpace.denseRange_denseSeq C(ι → Bool, ℝ)).closure_eq
    have hsub := hcl.closure_subset_iff.mpr (Set.range_subset_iff.mpr (hJ Λ))
    rw [hd] at hsub
    exact hsub (Set.mem_univ f)
  · intro h
    refine .of_integral (by rw [← Measure.fst, Measure.fst_compProd]) fun Λ g ↦ ?_
    have hb := g.norm_coe_le_norm
    rw [integral_joint κ (continuous_resampled β Λ g.continuous).measurable (abs_resampled_le hb),
      integral_joint κ g.continuous.measurable hb]
    refine integral_congr_ae ?_
    filter_upwards [h] with J hJ
    exact hJ Λ ⟨fun σ ↦ g (J, σ), g.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- A joint law satisfies the specification exactly when the couplings have the product law and, for
almost every `J`, the conditional law of the spins given `J` satisfies the DLR equations of the
Ising interaction with couplings `J`. -/
theorem isGibbs_iff_condKernel {ν : Measure (Config D)} [IsProbabilityMeasure ν] :
    IsGibbs γ β ν ↔ ν.map Prod.fst = disorder D γ ∧
      ∀ᵐ J ∂(disorder D γ), (model J).IsDLR β (lawAt ν.condKernel J) := by
  have hν : ν.fst ⊗ₘ ν.condKernel = ν := ν.disintegrate ν.condKernel
  constructor
  · intro h
    refine ⟨h.marginal, (isGibbs_compProd_iff _).mp ?_⟩
    rw [← h.marginal]
    change IsGibbs γ β (ν.fst ⊗ₘ ν.condKernel)
    rwa [hν]
  · rintro ⟨h1, h2⟩
    have h := (isGibbs_compProd_iff _).mpr h2
    rw [← h1] at h
    change IsGibbs γ β (ν.fst ⊗ₘ ν.condKernel) at h
    rwa [hν] at h

/-- A rule that assigns a spin law to the couplings commutes with translations, up to a null set. -/
def IsCovariant (γ : Measure ℝ) [IsProbabilityMeasure γ] (κ : Kernel (ι × ↥D → ℝ) (ι → Bool)) :
    Prop :=
  ∀ t : ι, ∀ᵐ J ∂(disorder D γ),
    κ (fun e ↦ J (e.1 + t, e.2)) = (κ J).map fun σ x ↦ σ (x + t)

omit [DecidableEq ι] in
/-- A covariant rule gives a stationary joint law. -/
theorem IsCovariant.isStationary {κ : Kernel (ι × ↥D → ℝ) (ι → Bool)} [IsMarkovKernel κ]
    (h : IsCovariant γ κ) : IsStationary (disorder D γ ⊗ₘ κ) := by
  intro t
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have hb := g.norm_coe_le_norm
  have hgm := g.continuous.measurable
  have hs : Measurable fun (J : ι × ↥D → ℝ) (e : ι × ↥D) ↦ J (e.1 + t, e.2) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply _
  have hσ : Measurable fun (σ : ι → Bool) (x : ι) ↦ σ (x + t) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply _
  rw [integral_map (measurable_shift t).aemeasurable hgm.aestronglyMeasurable,
    integral_joint κ (g := fun ω ↦ g (shift t ω)) (hgm.comp (measurable_shift t)) fun ω ↦ hb _,
    integral_joint κ hgm hb]
  have hint : AEStronglyMeasurable (fun J ↦ ∫ σ, g (J, σ) ∂(κ J)) (disorder D γ) :=
    (Integrable.of_bound (μ := disorder D γ ⊗ₘ κ) hgm.aestronglyMeasurable ‖g‖
      (.of_forall hb)).integral_compProd.aestronglyMeasurable
  conv_rhs => rw [← map_shift_disorder γ t]
  rw [integral_map hs.aemeasurable (by rw [map_shift_disorder]; exact hint)]
  refine integral_congr_ae ?_
  filter_upwards [h t] with J hJ
  have hm : Measurable fun σ : ι → Bool ↦ g ((fun e ↦ J (e.1 + t, e.2)), σ) :=
    hgm.comp (measurable_const.prodMk measurable_id)
  rw [hJ, integral_map hσ.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- **Covariant rules agree.** On `ℤ^d`, `d ≥ 1`, with independent standard Gaussian couplings, let
`κ` and `κ'` assign to almost every `J` a Gibbs measure for the couplings `J`, and suppose that both
commute with translations. Then `κ J = κ' J` for almost every `J`. The rules may be averages over
several Gibbs measures, so this does not say that the Gibbs measure at given couplings is unique. -/
theorem covariant_gibbs_unique {d : ℕ} (hd : 0 < d) (β : ℝ)
    (κ κ' : Kernel ((Fin d → ℤ) × ↥(nearest d) → ℝ) ((Fin d → ℤ) → Bool)) [IsMarkovKernel κ]
    [IsMarkovKernel κ']
    (hκ : ∀ᵐ J ∂(disorder (nearest d) (gaussianReal 0 1)), (model J).IsDLR β (lawAt κ J))
    (hκ' : ∀ᵐ J ∂(disorder (nearest d) (gaussianReal 0 1)), (model J).IsDLR β (lawAt κ' J))
    (hc : IsCovariant (gaussianReal 0 1) κ) (hc' : IsCovariant (gaussianReal 0 1) κ') :
    κ =ᵐ[disorder (nearest d) (gaussianReal 0 1)] κ' :=
  Kernel.ae_eq_of_compProd_eq (congrArg ProbabilityMeasure.toMeasure
    ((existsUnique_stationary hd β).unique
      (y₁ := ⟨disorder (nearest d) (gaussianReal 0 1) ⊗ₘ κ, inferInstance⟩)
      (y₂ := ⟨disorder (nearest d) (gaussianReal 0 1) ⊗ₘ κ', inferInstance⟩)
      ⟨(isGibbs_compProd_iff κ).mpr hκ, hc.isStationary⟩
      ⟨(isGibbs_compProd_iff κ').mpr hκ', hc'.isStationary⟩))

end StatMech.SpinGlass
