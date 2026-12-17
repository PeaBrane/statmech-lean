module

public import StatMech.Gibbs.Existence
import Mathlib.MeasureTheory.Constructions.Projective

/-! Uniqueness of the Gibbs state when every finite set can be enclosed by
a finite region with no interactions across its boundary. -/
@[expose] public section
open Finset Function MeasureTheory
namespace StatMech.Gibbs.Interaction

variable {ι E S : Type*} [DecidableEq ι] [DecidableEq E]
  [Fintype S] [Nonempty S] (H : Interaction ι S E) (β : ℝ)

/-- Every term meeting the region is supported entirely inside it. -/
def ClosedRegion (Λ : Finset ι) : Prop :=
  ∀ e ∈ Λ.biUnion H.incident, H.support e ⊆ Λ

/-- The boundary has no effect on the law of the spins in a closed region. -/
theorem weights_eq_of_closed {Λ : Finset ι} (hc : H.ClosedRegion Λ) (x y : ι → S) :
    H.weights β Λ x = H.weights β Λ y := by
  unfold weights
  congr 1
  funext a
  apply sum_congr rfl
  intro e he
  apply congrArg (H.score e)
  funext i
  have hi := hc e he i.property
  simp [updateFinset, hi]

variable [Countable ι] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]

/-- All finite-dimensional distributions are fixed by resampling a closed superset. -/
theorem unique_dlr_of_closed (hc : ∀ I : Finset ι, ∃ Λ, I ⊆ Λ ∧ H.ClosedRegion Λ) :
    ∃! μ, H.IsDLR β μ := by
  obtain ⟨μ, hμ⟩ := H.exists_dlr β
  refine ⟨μ, hμ, fun ν hν ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  let P := fun I : Finset ι ↦ (μ : Measure (ι → S)).map (I.restrict (π := fun _ ↦ S))
  have hp : IsProjectiveLimit (α := fun _ : ι ↦ S) (μ : Measure _) P := fun _ ↦ rfl
  refine IsProjectiveLimit.unique ?_ hp
  intro I
  obtain ⟨Λ, hI, hΛ⟩ := hc I
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let g : C(ι → S, ℝ) := ⟨fun x ↦ f (I.restrict x), f.continuous.comp I.continuous_restrict⟩
  let y := Classical.arbitrary (ι → S)
  have hr : H.resample β Λ g = fun _ ↦ H.resample β Λ g y := by
    funext x
    have hxy (a : ↥Λ → S) :
        I.restrict (updateFinset x Λ a) = I.restrict (updateFinset y Λ a) := by
      funext i
      simp [updateFinset, hI i.property]
    rw [resample, resample, H.weights_eq_of_closed β hΛ x y]
    congr 1
    funext a
    exact congrArg f (hxy a)
  unfold P
  rw [integral_map I.measurable_restrict.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map I.measurable_restrict.aemeasurable f.continuous.aestronglyMeasurable]
  change ∫ x, g x ∂ν = ∫ x, g x ∂μ
  rw [← hν Λ g, ← hμ Λ g, hr]
  simp

/-- Any interaction supported inside the classes of a finite-class equivalence
relation has a unique Gibbs state, for every inverse temperature and all scores. -/
theorem unique_dlr_of_finite_components (R : ι → ι → Prop) (hr : Equivalence R)
    (hf : ∀ i, {j | R i j}.Finite)
    (hs : ∀ e, ∀ i ∈ H.support e, ∀ j ∈ H.support e, R i j) :
    ∃! μ, H.IsDLR β μ := by
  apply H.unique_dlr_of_closed β
  intro I
  refine ⟨I.biUnion (fun i ↦ (hf i).toFinset), ?_, ?_⟩
  · exact fun i hi ↦ mem_biUnion.mpr ⟨i, hi, (hf i).mem_toFinset.mpr (hr.refl i)⟩
  intro e he j hj
  obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
  obtain ⟨k, hk, hki⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨k, hk, (hf k).mem_toFinset.mpr
    (hr.trans ((hf k).mem_toFinset.mp hki) (hs e i ((H.mem_incident i e).mp he) j hj))⟩

end StatMech.Gibbs.Interaction
