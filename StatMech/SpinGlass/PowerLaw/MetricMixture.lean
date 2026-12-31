module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent Bernoulli selection realizes the physical law with a bounded component. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory unitInterval

namespace StatMech.SpinGlass.PowerLaw.Metric

/-- Take the first draw on a success and the second draw otherwise. -/
def selectedDraw (x : Bool × ℝ × ℝ) : ℝ := if x.1 then x.2.1 else x.2.2

theorem measurable_selectedDraw : Measurable selectedDraw :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Sampling the two candidate laws in advance requires no integrability of
either law. -/
theorem selectedDraw_law (p : I) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ((bernoulliMeasure true false p).prod (μ.prod ν)).map selectedDraw =
      toNNReal p • μ + toNNReal (σ p) • ν := by
  ext s hs
  rw [Measure.map_apply measurable_selectedDraw hs,
    Measure.prod_apply (measurable_selectedDraw hs), bernoulliMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, add_apply, smul_apply, smul_apply]
  have ht : (selectedDraw ∘ Prod.mk true) ⁻¹' s = Prod.fst ⁻¹' s := rfl
  have hf : (selectedDraw ∘ Prod.mk false) ⁻¹' s = Prod.snd ⁻¹' s := rfl
  rw [← Set.preimage_comp, ← Set.preimage_comp, ht, hf,
    ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_snd hs,
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]

/-- One independent mask vector and independent success and failure vectors give
the intended joint law of the original multipliers. -/
theorem selectedDraw_law_pi {E : Type*} [Fintype E] (p : I) (μ ν : E → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi fun _ : E ↦ bernoulliMeasure true false p).prod
      ((Measure.pi μ).prod (Measure.pi ν))).map
      (fun x i ↦ selectedDraw (x.1 i, x.2.1 i, x.2.2 i)) =
      Measure.pi (fun i ↦ toNNReal p • μ i + toNNReal (σ p) • ν i) := by
  let M := fun _ : E ↦ bernoulliMeasure true false p
  let e := (MeasurableEquiv.arrowProdEquivProdArrow Bool (ℝ × ℝ) E).trans
    ((MeasurableEquiv.refl (E → Bool)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ E))
  have h : MeasurePreserving e (Measure.pi fun i ↦ (M i).prod ((μ i).prod (ν i)))
      ((Measure.pi M).prod ((Measure.pi μ).prod (Measure.pi ν))) :=
    (measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) E M
      (fun i ↦ (μ i).prod (ν i))).trans
      ((MeasurePreserving.id (Measure.pi M)).prod
        (measurePreserving_arrowProdEquivProdArrow ℝ ℝ E μ ν))
  let f (x : E → Bool × ℝ × ℝ) (i : E) := selectedDraw (x i)
  have hm : Measurable f := Measurable.of_eval fun i ↦
    measurable_selectedDraw.comp (measurable_pi_apply i)
  change ((Measure.pi M).prod ((Measure.pi μ).prod (Measure.pi ν))).map (f ∘ e.symm) = _
  rw [← Measure.map_map hm e.symm.measurable, (h.symm e).map_eq]
  change (Measure.pi fun i ↦ (M i).prod ((μ i).prod (ν i))).map
    (fun x i ↦ selectedDraw (x i)) = _
  rw [Measure.pi_map_pi (fun _ ↦ measurable_selectedDraw.aemeasurable)]
  exact congrArg Measure.pi (funext fun i ↦ selectedDraw_law p (μ i) (ν i))

end StatMech.SpinGlass.PowerLaw.Metric
