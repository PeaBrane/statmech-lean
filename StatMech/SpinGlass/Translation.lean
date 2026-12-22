module

public import StatMech.SpinGlass.Specification

/-!
# Translations and finite-volume joint laws

Resampling commutes with translations when the resampled set is translated as well. In a finite set
with plus pins, the couplings are drawn first and then one Gibbs sample. This joint law satisfies
the Gibbs specification in every smaller set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

/-- The bijection between the sites of a finite set and of its translate. -/
private def siteEquiv (Λ : Finset ι) (x : ι) : ↥Λ ≃ ↥(Λ.image (· + x)) where
  toFun y := ⟨y + x, mem_image_of_mem _ y.prop⟩
  invFun y := ⟨y - x, by
    obtain ⟨z, hz, h⟩ := mem_image.mp y.prop
    rwa [← h, add_sub_cancel_right]⟩
  left_inv y := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

private theorem mem_translate {Λ : Finset ι} {x y : ι} : y + x ∈ Λ.image (· + x) ↔ y ∈ Λ := by
  simp

private theorem overwrite_shift (Λ : Finset ι) (x : ι) (b : ↥(Λ.image (· + x)) → Bool)
    (ω : Config D) : overwrite Λ (b ∘ siteEquiv Λ x) (shift x ω) =
      shift x (overwrite (Λ.image (· + x)) b ω) := by
  refine Prod.ext rfl (funext fun y ↦ ?_)
  by_cases hy : y ∈ Λ
  · simp only [overwrite, shift, updateFinset, hy, mem_translate.mpr hy, dite_true, comp_apply,
      siteEquiv, Equiv.coe_fn_mk]
  · have : y + x ∉ Λ.image (· + x) := fun h ↦ hy (mem_translate.mp h)
    simp only [overwrite, shift, updateFinset, hy, this, dite_false]

omit [DecidableEq ι] in
theorem link_shift (σ : ι → Bool) (x : ι) (e : ι × ↥D) :
    link (fun y ↦ σ (y + x)) e = link σ (e.1 + x, e.2) := by
  simp only [link, add_right_comm _ e.2.val x]

private theorem mass_shift (β : ℝ) (Λ : Finset ι) (x : ι) (b : ↥(Λ.image (· + x)) → Bool)
    (ω : Config D) : ((model (shift x ω).1).weights β Λ (shift x ω).2).mass (b ∘ siteEquiv Λ x) =
      ((model ω.1).weights β (Λ.image (· + x)) ω.2).mass b := by
  rw [weights_mass, weights_mass]
  congr 2
  have h := congrArg Prod.snd (overwrite_shift Λ x b ω)
  change updateFinset (shift x ω).2 Λ (b ∘ siteEquiv Λ x) = _ at h
  rw [h]
  refine sum_nbij' (fun e ↦ (e.1 + x, e.2)) (fun e ↦ (e.1 - x, e.2)) (fun e he ↦ ?_)
    (fun e he ↦ ?_) (fun e _ ↦ by simp) (fun e _ ↦ by simp) (fun e _ ↦ ?_)
  · rw [mem_touching] at he ⊢
    rw [add_right_comm, mem_translate, mem_translate]
    exact he
  · rw [mem_touching] at he ⊢
    have h1 : e.1 - x ∈ Λ ↔ e.1 ∈ Λ.image (· + x) := by
      rw [← mem_translate (x := x), sub_add_cancel]
    have h2 : e.1 - x + e.2 ∈ Λ ↔ e.1 + e.2 ∈ Λ.image (· + x) := by
      rw [← mem_translate (x := x), add_right_comm, sub_add_cancel]
    exact (or_congr h1 h2).mpr he
  · exact congrArg _ (link_shift (updateFinset ω.2 (Λ.image (· + x)) b) x e)

/-- Resampling in `Λ` after a translation is resampling in the translate of `Λ` before it. -/
theorem resampled_shift (β : ℝ) (Λ : Finset ι) (x : ι) (g : Config D → ℝ) (ω : Config D) :
    resampled β Λ g (shift x ω) =
      resampled β (Λ.image (· + x)) (fun ω ↦ g (shift x ω)) ω := by
  let e : (↥(Λ.image (· + x)) → Bool) ≃ (↥Λ → Bool) :=
    Equiv.arrowCongr (siteEquiv Λ x).symm (Equiv.refl Bool)
  have he (b) : e b = b ∘ siteEquiv Λ x := rfl
  have ht : ((model (shift x ω).1).weights β Λ (shift x ω).2).total =
      ((model ω.1).weights β (Λ.image (· + x)) ω.2).total := by
    unfold Weight.total
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun b _ ↦ mass_shift β Λ x b ω
  rw [resampled_eq, resampled_eq, ← Equiv.sum_comp e]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [he, Weight.prob, Weight.prob, ht, mass_shift, overwrite_shift]

section Seed

variable (D) (γ : Measure ℝ) [IsProbabilityMeasure γ] (β : ℝ) (Λ : Finset ι)

/-- The joint law in a finite set with plus pins: independent couplings, then one Gibbs sample. -/
def seed : Measure (Config D) :=
  ∑ a : ↥Λ → Bool, ((disorder D γ).withDensity fun J ↦
    ENNReal.ofReal (((model J).weights β Λ plus).prob a)).map fun J ↦ (J, updateFinset plus Λ a)

variable [Countable ι]

theorem measurable_plusProb (a : ↥Λ → Bool) :
    Measurable fun J : ι × ↥D → ℝ ↦ ((model J).weights β Λ plus).prob a :=
  ((continuous_prob β Λ a).comp (continuous_id.prodMk continuous_const)).measurable

scoped instance : IsFiniteMeasure (seed D γ β Λ) := by
  have h (a : ↥Λ → Bool) : IsFiniteMeasure ((disorder D γ).withDensity fun J ↦
      ENNReal.ofReal (((model J).weights β Λ plus).prob a)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound
      (measurable_plusProb D β Λ a).aestronglyMeasurable 1 (.of_forall fun J ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Weight.prob_nonneg _ _)]
        exact prob_le_one _ _)).2
  unfold seed
  infer_instance

/-- Expectations under the finite-volume joint law are disorder means of pinned means. -/
theorem integral_seed {g : Config D → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω ∂(seed D γ β Λ) = ∫ J, pinned β Λ g J plus ∂(disorder D γ) := by
  have hp (a : ↥Λ → Bool) : Measurable fun J : ι × ↥D → ℝ ↦ (J, updateFinset plus Λ a) :=
    measurable_id.prodMk measurable_const
  have hq := measurable_plusProb D β Λ
  have hf (a : ↥Λ → Bool) : IsFiniteMeasure ((disorder D γ).withDensity fun J ↦
      ENNReal.ofReal (((model J).weights β Λ plus).prob a)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound
      (hq a).aestronglyMeasurable 1 (.of_forall fun J ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Weight.prob_nonneg _ _)]
        exact prob_le_one _ _)).2
  unfold seed
  rw [integral_finsetSum_measure fun a _ ↦ Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall hC)]
  simp only [pinned_eq]
  rw [integral_finsetSum _ fun a _ ↦ ?_]
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [integral_map (hp a).aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (hq a).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun J ↦ ?_)
    simp only [ENNReal.toReal_ofReal (Weight.prob_nonneg _ _), smul_eq_mul]
  · refine .of_bound ((hq a).mul (hg.comp (hp a))).aestronglyMeasurable C (.of_forall fun J ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Weight.prob_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prob_le_one _ _)).trans (hC _)

/-- The finite-volume joint law is invariant under resampling in every smaller set. -/
theorem integral_seed_resampled {Δ : Finset ι} (h : Δ ⊆ Λ) {g : Config D → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, resampled β Δ g ω ∂(seed D γ β Λ) = ∫ ω, g ω ∂(seed D γ β Λ) := by
  rw [integral_seed D γ β Λ (continuous_resampled β Δ hg).measurable (abs_resampled_le hC),
    integral_seed D γ β Λ hg.measurable hC]
  refine integral_congr_ae (.of_forall fun J ↦ ?_)
  exact (model J).resample_resample β h (fun σ ↦ g (J, σ)) plus

scoped instance : IsProbabilityMeasure (seed D γ β Λ) := by
  refine ⟨?_⟩
  have h := integral_seed D γ β Λ (g := fun _ ↦ 1) measurable_const (C := 1) (by simp)
  simp only [pinned_const, integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

end Seed

omit [DecidableEq ι] in
/-- The law of independent couplings is invariant under translations. -/
theorem map_shift_disorder (γ : Measure ℝ) [IsProbabilityMeasure γ] (x : ι) :
    (disorder D γ).map (fun J (e : ι × ↥D) ↦ J (e.1 + x, e.2)) = disorder D γ := by
  let e : ι × ↥D ≃ ι × ↥D := (Equiv.subRight x).prodCongr (Equiv.refl _)
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ι × ↥D ↦ γ) e
  unfold disorder
  convert h using 2
  funext J i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp [e]

end StatMech.SpinGlass
