module

public import StatMech.Gibbs.Existence
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Kernel.Proper
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gibbs resampling as conditional probabilities

The finite-volume law is a proper Markov kernel from the exterior σ-algebra. Hence the
continuous-test DLR equations imply the conditional probability formula for all Borel sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function

namespace StatMech.Gibbs

variable {ι S E : Type*} [MeasurableSpace S] [DecidableEq ι]

/-- Events observable from the spins outside the specified finite volume. -/
abbrev exterior (S : Type*) [MeasurableSpace S] (Λ : Finset ι) : MeasurableSpace (ι → S) :=
  cylinderEvents (X := fun _ ↦ S) (Λ : Set ι)ᶜ

theorem measurable_update_exterior (Λ : Finset ι) (a : ↥Λ → S) :
    Measurable[exterior S Λ] fun x : ι → S ↦ updateFinset x Λ a := by
  refine @Measurable.of_eval _ _ _ (exterior S Λ) _ _ fun i ↦ ?_
  by_cases hi : i ∈ Λ
  · simp only [updateFinset, dite_eq_left hi]
    exact measurable_const
  · simp only [updateFinset, dite_eq_right hi]
    exact measurable_cylinderEvent_apply hi

theorem update_mem_exterior {Λ : Finset ι} {B : Set (ι → S)}
    (hB : MeasurableSet[exterior S Λ] B) (a : ↥Λ → S) (x : ι → S) :
    updateFinset x Λ a ∈ B ↔ x ∈ B := by
  let r := fun y : ι → S ↦ updateFinset y Λ a
  have h : exterior S Λ ≤ MeasurableSpace.pi.comap r := by
    suffices hm : @Measurable _ _ (MeasurableSpace.pi.comap r) (exterior S Λ) id from
      by simpa using hm.comap_le
    refine measurable_cylinderEvents_iff.mpr fun i hi ↦ ?_
    have hm := (measurable_pi_apply i).comp
      (comap_measurable (m := MeasurableSpace.pi) r)
    simpa only [comp_def, r, updateFinset, dite_eq_right (show i ∉ Λ from hi), id_eq] using hm
  obtain ⟨C, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (h B hB)
  change updateFinset (updateFinset x Λ a) Λ a ∈ C ↔ updateFinset x Λ a ∈ C
  rw [updateFinset_updateFinset_of_subset (Finset.Subset.refl Λ)]

namespace Interaction

variable [DecidableEq E] [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [Countable ι] [BorelSpace S] (H : Interaction ι S E) (β : ℝ)

/-- The resampling law depends measurably only on the exterior configuration. -/
def kernel (Λ : Finset ι) : Kernel[exterior S Λ, MeasurableSpace.pi] (ι → S) (ι → S) :=
  @Kernel.mk _ _ (exterior S Λ) MeasurableSpace.pi (fun x ↦ H.law β Λ x) <| by
    have hm (a : ↥Λ → S) :
        Measurable[exterior S Λ] (fun x ↦ (H.weights β Λ x).mass a) :=
      (measurable_const.mul
        ((H.continuous_localScore Λ).measurable.comp (measurable_update_exterior Λ a))).exp
    have hz : Measurable[exterior S Λ] (fun x ↦ (H.weights β Λ x).total) :=
      Finset.measurable_fun_sum _ fun a _ ↦ hm a
    refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    exact (hz.inv.mul (hm a)).ennreal_ofReal.mul ((Measure.measurable_coe hB).comp
      (Measure.measurable_dirac.comp (measurable_update_exterior Λ a)))

instance (Λ : Finset ι) : IsMarkovKernel (H.kernel β Λ) :=
  ⟨fun x ↦ (H.law β Λ x).property⟩

theorem kernel_proper (Λ : Finset ι) : (H.kernel β Λ).IsProper := by
  refine Kernel.IsProper.of_inter_eq_indicator_mul cylinderEvents_le_pi fun A hA B hB x ↦ ?_
  have hd (a : ↥Λ → S) :
      Measure.dirac (updateFinset x Λ a) (A ∩ B) =
        B.indicator 1 x * Measure.dirac (updateFinset x Λ a) A := by
    rw [Measure.dirac_apply' _ (hA.inter (cylinderEvents_le_pi _ hB)), Measure.dirac_apply' _ hA]
    have hi := update_mem_exterior hB a x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      by_cases hy : updateFinset x Λ a ∈ A
      · rw [Set.indicator_of_mem (show updateFinset x Λ a ∈ A ∩ B from ⟨hy, hi.mpr hx⟩),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show updateFinset x Λ a ∉ A ∩ B from fun h ↦ hy h.1),
          Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx, zero_mul, Set.indicator_of_notMem
        (show updateFinset x Λ a ∉ A ∩ B from fun h ↦ hx (hi.mp h.2))]
  change (H.law β Λ x : Measure _) (A ∩ B) = _ * (H.law β Λ x : Measure _) A
  simp only [law, Weight.law, ProbabilityMeasure.coe_mk, sum_apply, smul_apply,
    smul_eq_mul, hd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem invariant_iff_bind {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [HasOuterApproxClosed X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : ProbabilityMeasure X) :
    (∀ f : C(X, ℝ), ∫ x, (∫ y, f y ∂(K x)) ∂μ = ∫ x, f x ∂μ) ↔
      (μ : Measure X).bind K = (μ : Measure X) := by
  have hcomp (f : C(X, ℝ)) :
      ∫ z, f z ∂((μ : Measure X).bind K) = ∫ x, (∫ y, f y ∂(K x)) ∂μ := by
    have hi : Integrable f ((μ : Measure X).bind K) :=
      (ContinuousMap.equivBoundedOfCompact _ _ f).integrable _
    exact Kernel.integral_comp (η := K) (κ := Kernel.const Unit (μ : Measure X))
      (a := ()) (f := f) hi
  constructor
  · intro h
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    exact (hcomp f.toContinuousMap).trans (h f.toContinuousMap)
  · intro h f
    rw [← hcomp, h]

private theorem fixed_iff_bind (Λ : Finset ι) (μ : ProbabilityMeasure (ι → S)) :
    (∀ f : C(ι → S, ℝ), ∫ x, H.resample β Λ f x ∂μ = ∫ x, f x ∂μ) ↔
      (μ : Measure _).bind (H.kernel β Λ) = (μ : Measure _) := by
  let K : Kernel (ι → S) (ι → S) :=
    ⟨H.kernel β Λ, (H.kernel β Λ).measurable.mono cylinderEvents_le_pi le_rfl⟩
  have : IsMarkovKernel K := ⟨fun x ↦ (H.law β Λ x).property⟩
  have hk (x : ι → S) (f : C(ι → S, ℝ)) :
      ∫ y, f y ∂(K x) = H.resample β Λ f x := H.integral_law β Λ x f
  have h := invariant_iff_bind K μ
  simp only [hk] at h
  exact h

/-- A second resampling in a smaller volume leaves the entire law unchanged. -/
theorem kernel_consistent {Λ Δ : Finset ι} (h : Λ ⊆ Δ) (x : ι → S) :
    (H.kernel β Δ x).bind (H.kernel β Λ) = H.kernel β Δ x := by
  refine (H.fixed_iff_bind β Λ (H.law β Δ x)).mp fun f ↦ ?_
  rw [integral_law, integral_law]
  exact H.resample_resample β h f x

/-- On this compact spin space, the continuous tests characterize invariance as measures. -/
theorem isDLR_iff_bind (μ : ProbabilityMeasure (ι → S)) :
    H.IsDLR β μ ↔ ∀ Λ, (μ : Measure _).bind (H.kernel β Λ) = (μ : Measure _) :=
  forall_congr' fun Λ ↦ H.fixed_iff_bind β Λ μ

/-- For a Gibbs law, the kernel evaluated at A is a version of the conditional probability
of A given the outside spins. -/
theorem IsDLR.conditional {H : Interaction ι S E} {β : ℝ} {μ : ProbabilityMeasure (ι → S)}
    (h : H.IsDLR β μ) (Λ : Finset ι) {A B : Set (ι → S)}
    (hA : MeasurableSet A) (hB : MeasurableSet[exterior S Λ] B) :
    ∫⁻ x in B, H.kernel β Λ x A ∂μ = (μ : Measure _) (A ∩ B) := by
  rw [(H.kernel_proper β Λ).setLIntegral_eq_comp cylinderEvents_le_pi hA hB,
    (H.isDLR_iff_bind β μ).mp h Λ]

/-- Existence of an infinite-volume law with the prescribed finite-region conditional
probabilities, simultaneously for every Borel event A and every exterior event B. -/
theorem exists_conditional :
    ∃ μ : ProbabilityMeasure (ι → S), ∀ Λ : Finset ι, ∀ A B : Set (ι → S),
      MeasurableSet A → MeasurableSet[exterior S Λ] B →
        ∫⁻ x in B, H.kernel β Λ x A ∂μ = (μ : Measure _) (A ∩ B) := by
  obtain ⟨μ, hμ⟩ := H.exists_dlr β
  exact ⟨μ, fun Λ _ _ hA hB ↦ hμ.conditional Λ hA hB⟩

end Interaction
end StatMech.Gibbs
