module

public import StatMech.Percolation.HalfSpace.Opening
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Independent edges

For independent edges, an event that does not depend on `e` is independent of the state of `e`, and
the law is invariant under every relabelling of the edges that preserves the probabilities.
-/

@[expose] public section
noncomputable section
open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StatMech.HalfSpace

/-- The law `bernoulliMeasure true false p` gives the weight `p` to `true`. -/
theorem bernoulliMeasure_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm

variable {ι X : Type*} [MeasurableSpace X]

theorem measurable_update_prod [DecidableEq ι] (e : ι) :
    Measurable fun q : (ι → X) × X ↦ update q.1 e q.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i = e
  · subst h
    simpa only [update_self] using measurable_snd
  · simp only [update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

variable (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]

/-- Drawing one coordinate again does not change a product measure. -/
theorem map_update_infinitePi [DecidableEq ι] (e : ι) :
    ((Measure.infinitePi ν).prod (ν e)).map (fun q ↦ update q.1 e q.2) = Measure.infinitePi ν := by
  refine Measure.eq_infinitePi ν fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_update_prod e) (.pi s.countable_toSet fun i _ ↦ ht i)]
  have he : (fun q : (ι → X) × X ↦ update q.1 e q.2) ⁻¹' Set.pi s t =
      Set.pi (s.erase e) t ×ˢ {b | e ∈ s → b ∈ t e} := by
    ext ⟨ω, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, mem_erase, Set.mem_ofPred_eq]
    constructor
    · refine fun h ↦ ⟨fun i hi ↦ ?_, fun hs ↦ ?_⟩
      · simpa only [update_of_ne hi.1] using h i hi.2
      · simpa only [update_self] using h e hs
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hie : i = e
      · subst hie
        simpa only [update_self] using h₂ hi
      · simpa only [update_of_ne hie] using h₁ i ⟨hie, hi⟩
  rw [he, Measure.prod_prod, Measure.infinitePi_pi ν fun i _ ↦ ht i]
  by_cases hs : e ∈ s
  · simp only [hs, true_imp_iff, Set.ofPred_mem_eq]
    exact prod_erase_mul s (fun i ↦ ν i (t i)) hs
  · simp only [hs, false_imp_iff, Set.ofPred_true, measure_univ, mul_one, erase_eq_of_notMem hs]

/-- A product measure is invariant under a relabelling of the coordinates that preserves the
factors. -/
theorem measurePreserving_relabel (φ : ι ≃ ι) (h : ∀ i, ν (φ i) = ν i) :
    MeasurePreserving (fun ω i ↦ ω (φ i)) (Measure.infinitePi ν) (Measure.infinitePi ν) := by
  have hm : Measurable fun (ω : ι → X) i ↦ ω (φ i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (φ i)
  refine ⟨hm, Measure.eq_infinitePi ν fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i)]
  have he : (fun (ω : ι → X) i ↦ ω (φ i)) ⁻¹' Set.pi s t =
      Set.pi (s.map φ.toEmbedding) fun i ↦ t (φ.symm i) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, mem_map_equiv]
    exact ⟨fun h i hi ↦ by simpa using h _ hi,
      fun h i hi ↦ by simpa using h (φ i) (by simpa using hi)⟩
  rw [he, Measure.infinitePi_pi ν fun i _ ↦ ht _, prod_map]
  exact prod_congr rfl fun i _ ↦ by simp [h]

/-- For independent edges, an event that does not depend on `e` is independent of the state of
`e`. -/
theorem infinitePi_inter_true [DecidableEq ι] (p : ι → unitInterval) (e : ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) (he : Off e A) :
    Measure.infinitePi (fun e ↦ bernoulliMeasure true false (p e)) (A ∩ {ω | ω e = true}) =
      ENNReal.ofReal (p e) * Measure.infinitePi (fun e ↦ bernoulliMeasure true false (p e)) A := by
  have hB : MeasurableSet {ω : ι → Bool | ω e = true} := by
    change MeasurableSet ((fun ω : ι → Bool ↦ ω e) ⁻¹' {true})
    exact measurable_pi_apply e (measurableSet_singleton true)
  conv_lhs => rw [← map_update_infinitePi (fun e ↦ bernoulliMeasure true false (p e)) e]
  rw [Measure.map_apply (measurable_update_prod e) (hA.inter hB)]
  have hs : (fun q : (ι → Bool) × Bool ↦ update q.1 e q.2) ⁻¹' (A ∩ {ω | ω e = true}) =
      A ×ˢ {true} := by
    ext ⟨ω, b⟩
    exact and_congr (he ω b) (by simp)
  rw [hs, Measure.prod_prod, bernoulliMeasure_true, mul_comm]

end StatMech.HalfSpace
