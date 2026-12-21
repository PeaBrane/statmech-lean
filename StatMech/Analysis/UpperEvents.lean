module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Order.UpperLower.Basic

/-!
# Weak limits of increasing laws on Boolean configurations

An open upper event has finite witnesses. Monotonicity on the corresponding clopen events
gives the upper bound complementary to the portmanteau lower bound.
-/

@[expose] public section
open MeasureTheory Filter Topology

namespace StatMech

private theorem upper_clopen_exhaustion {ι : Type} {U : Set (ι → Bool)}
    (ho : IsOpen U) (hu : IsUpperSet U) :
    ∃ V : Finset ι → Set (ι → Bool), Monotone V ∧ (⋃ s, V s) = U ∧
      ∀ s, IsClopen (V s) ∧ IsUpperSet (V s) := by
  classical
  let fill (s : Finset ι) (x : ↥s → Bool) : ι → Bool :=
    fun i ↦ if hi : i ∈ s then x ⟨i, hi⟩ else false
  let cut (s : Finset ι) (x : ι → Bool) := fill s (fun i ↦ x i)
  refine ⟨fun s ↦ cut s ⁻¹' U, ?_, ?_, ?_⟩
  · intro s t hst x hx
    refine hu (a := cut s x) (b := cut t x) ?_ hx
    intro i
    by_cases hi : i ∈ s
    · simp [cut, fill, hi, hst hi]
    · simp [cut, fill, hi, Bool.false_le]
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      refine hu (a := cut s x) ?_ hs
      intro i
      by_cases hi : i ∈ s <;> simp [cut, fill, hi, Bool.false_le]
    · intro hx
      have ht : Tendsto (fun s ↦ cut s x) atTop (𝓝 x) := by
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_finset_mem_atTop i] with s hi
        simp [cut, fill, hi]
      exact (ht.eventually (ho.mem_nhds hx)).exists
  · intro s
    have hc : Continuous (fun x : ι → Bool ↦ fun i : s ↦ x i) :=
      continuous_pi fun i ↦ continuous_apply i.val
    refine ⟨(isClopen_discrete (fill s ⁻¹' U)).preimage hc, hu.preimage ?_⟩
    intro x y hxy i
    by_cases hi : i ∈ s <;> simp [cut, fill, hi, hxy i]

/-- Weak convergence extends to open upper events when clopen upper event probabilities
increase along the sequence. No null boundary assumption is needed. -/
theorem tendsto_upper_event {ι : Type} [Countable ι]
    {ν : ℕ → ProbabilityMeasure (ι → Bool)} {μ : ProbabilityMeasure (ι → Bool)}
    (h : ∀ U : Set (ι → Bool), IsClopen U → IsUpperSet U →
      Monotone (fun r ↦ (ν r : Measure (ι → Bool)).real U))
    (ht : Tendsto ν atTop (𝓝 μ)) (U : Set (ι → Bool)) (ho : IsOpen U) (hu : IsUpperSet U) :
    Tendsto (fun r ↦ (ν r : Measure (ι → Bool)).real U) atTop
      (𝓝 ((μ : Measure (ι → Bool)).real U)) := by
  obtain ⟨V, hm, hU, hV⟩ := upper_clopen_exhaustion ho hu
  have hle (r : ℕ) : (ν r : Measure (ι → Bool)) U ≤ (μ : Measure (ι → Bool)) U := by
    rw [← hU, hm.measure_iUnion, hm.measure_iUnion]
    refine iSup_mono fun s ↦ ?_
    obtain ⟨hc, hs⟩ := hV s
    have hmono : Monotone (fun n ↦ (ν n : Measure (ι → Bool)) (V s)) :=
      fun _ _ hij ↦ (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (h _ hc hs hij)
    exact hmono.ge_of_tendsto
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
        (by rw [hc.frontier_eq, measure_empty])) r
  have hlim := tendsto_of_le_liminf_of_limsup_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho)
    (limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall hle))
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end StatMech
