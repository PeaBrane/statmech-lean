module

public import StatMech.FK.Tiles.TipAnnuli
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Local limits of the positive cap law

A single subsequence works for every finite switch reading. Compactness
gives existence without choosing a canonical cap pairing or identifying
the limit with the slit-plane law. For the latter, the pairings matter.
-/

@[expose] public section
noncomputable section
open Real Filter Finset MeasureTheory Classical Topology
namespace StatMech.Tiles
open LocalLaw

/-- Continuity on the product space of switches holds for any finite reading. -/
theorem LocalLaw.IsCylinder.continuous {f : Plane → ℝ} (hf : IsCylinder f) : Continuous f := by
  obtain ⟨s, hs⟩ := hf
  have hd : DependsOn f (s : Set (ℤ × ℤ)) := fun {_ _} ↦ hs _ _
  obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp hd
  rw [hg]
  exact (continuous_of_discreteTopology (f := g)).comp
    (continuous_pi fun x ↦ continuous_apply x.val)

namespace Diagram

variable {M : ℕ} [NeZero M] {lam : ℝ}

/-- Represent the original torus cap average as integration on periodic switches.
This is a probability measure for each fixed completion. -/
theorem cap_probability (D : Diagram M) (cap : Flag M → Flag M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    ∃ μ : ProbabilityMeasure Plane, ∀ f : Plane → ℝ,
      (∫ ω, f ω ∂(μ : Measure Plane)) = D.capMean lam cap (f ∘ periodic) := by
  let Z := ∑ σ, D.capWeight lam cap σ
  let p := fun σ ↦ D.capWeight lam cap σ / Z
  have hp : 0 < Z := D.sum_capWeight_pos cap h₀ h₁
  have hn (σ) : 0 ≤ p σ := div_nonneg (D.capWeight_pos cap h₀ h₁ σ).le hp.le
  have one : ∑ σ, p σ = 1 := by
    unfold p
    rw [← sum_div, div_self hp.ne']
  let μ : Measure Plane := ∑ σ, ENNReal.ofReal (p σ) • Measure.dirac (periodic σ)
  have prob : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hn σ), one, ENNReal.ofReal_one]
  refine ⟨⟨μ, prob⟩, fun f ↦ ?_⟩
  change (∫ ω, f ω ∂μ) = _
  unfold μ
  rw [integral_finsetSum_measure (fun σ _ ↦
    (integrable_dirac (f := f) (a := periodic σ) (by simp)).smul_measure
      (ENNReal.ofReal_ne_top (r := p σ))), capMean, sum_div]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hn σ), smul_eq_mul]
  change D.capWeight lam cap σ / Z * f (periodic σ) = D.capWeight lam cap σ * f (periodic σ) / Z
  exact div_mul_eq_mul_div _ _ _

/-- No assumption on convergence, diagram regularity or cap consistency.
A prescribed local limit, if needed, must be identified separately. -/
theorem cap_subsequence {N : ℕ → ℕ} [∀ j, NeZero (N j)] (E : ∀ j, Diagram (N j))
    (caps : ∀ j, Flag (N j) → Flag (N j)) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    ∃ (f : ℕ → ℕ) (_ : StrictMono f) (ν : ProbabilityMeasure Plane),
      Converges atTop (fun j ↦ N (f j)) (fun j ↦ (E (f j)).capMean lam (caps (f j)))
        (fun h ↦ ∫ ω, h ω ∂(ν : Measure Plane)) := by
  choose μ laws using fun j ↦ (E j).cap_probability (caps j) h₀ h₁
  obtain ⟨ν, f, inc, lim⟩ := CompactSpace.tendsto_subseq μ
  refine ⟨f, inc, ν, fun g cyl ↦ ?_⟩
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
    (BoundedContinuousFunction.mkOfCompact ⟨g, cyl.continuous⟩)
  change Tendsto (fun j ↦ ∫ ω, g ω ∂(μ (f j) : Measure Plane)) atTop
    (𝓝 (∫ ω, g ω ∂(ν : Measure Plane))) at t
  simpa only [laws] using t

end Diagram
end StatMech.Tiles
