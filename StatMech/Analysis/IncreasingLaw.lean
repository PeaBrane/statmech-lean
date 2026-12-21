module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.UpperLower.Basic

/-!
# Increasing laws on a countable Boolean cube

Clopen upper sets form a generating π-system. Monotonicity fixes their masses at every
weak cluster point, so compactness gives convergence of the entire sequence.
-/

@[expose] public section
open MeasureTheory Filter Topology

namespace StatMech

variable {ι : Type} [Countable ι]

open MeasurableSpace in
private theorem law_ext_clopen_upper {μ ν : ProbabilityMeasure (ι → Bool)}
    (h : ∀ U : Set (ι → Bool), IsClopen U → IsUpperSet U →
      (μ : Measure (ι → Bool)) U = (ν : Measure (ι → Bool)) U) : μ = ν := by
  let C := {U : Set (ι → Bool) | IsClopen U ∧ IsUpperSet U}
  have hπ : IsPiSystem C := fun _ hs _ ht _ ↦ ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite C ?_ hπ (fun U hU ↦ h U hU.1 hU.2) (by simp)
  refine le_antisymm ?_ (generateFrom_le fun _ hU ↦ hU.1.isOpen.measurableSet)
  change Measurable[generateFrom C] (id : (ι → Bool) → (ι → Bool))
  let : MeasurableSpace (ι → Bool) := generateFrom C
  refine measurable_pi_iff.mpr fun i ↦ measurable_to_bool (measurableSet_generateFrom ?_)
  exact ⟨(isClopen_discrete {true}).preimage (continuous_apply i),
    fun _ _ hxy hx ↦ Bool.le_iff_imp.mp (hxy i) hx⟩

/-- Increasing probabilities on clopen upper sets imply weak convergence of the full law. -/
theorem exists_tendsto_increasing_law (ν : ℕ → ProbabilityMeasure (ι → Bool))
    (h : ∀ U : Set (ι → Bool), IsClopen U → IsUpperSet U →
      Monotone (fun r ↦ (ν r : Measure (ι → Bool)).real U)) :
    ∃ μ : ProbabilityMeasure (ι → Bool), Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map ν atTop)
  refine ⟨μ, le_nhds_of_unique_clusterPt fun ρ hρ ↦ law_ext_clopen_upper fun U hc hu ↦ ?_⟩
  let ev := fun P : ProbabilityMeasure (ι → Bool) ↦ (P : Measure (ι → Bool)) U
  have hmono : Monotone (ev ∘ ν) := fun _ _ hrs ↦
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h U hc hu hrs)
  have ht : Tendsto ev (map ν atTop) (𝓝 (⨆ r, ev (ν r))) :=
    tendsto_map' (tendsto_atTop_iSup hmono)
  have he (P) : ContinuousAt ev P :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (μs := id) (μ := P)
      tendsto_id (E := U) (by rw [hc.frontier_eq, measure_empty])
  exact (eq_of_nhds_neBot (hρ.map (he ρ) ht)).trans (eq_of_nhds_neBot (hμ.map (he μ) ht)).symm

end StatMech
