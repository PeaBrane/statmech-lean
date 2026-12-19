module

public import StatMech.CFT.RephaseFusion

/-!
# The weighted four-spin comparison before normalization

For the word ++-- the lattice coupling is the same at both equal pairs.
The reference uses the coupling of the colliding charge. Scalar realizations
in a common right frame give the charts of §12 for the weighted difference,
including when a reference coupling vanishes.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open Fusion

/-- Separate scalar realizations of the ++-- correlations, with the reference
coupling selected by the equal pair. No relative normalization has been chosen. -/
def FourComparison (F G : Correlations) (g : ℝ) (b : Bool → ℂ) : Prop :=
  ∃ B : Fusion.Basis (n := 3) (fourWord 0), B.Realizes F g ∧ B.Reference G b

namespace FourComparison

variable {F G : Correlations} {g : ℝ} {b : Bool → ℂ}
  {C : RightCharts 3} {p : Fusion.Pair 3} {y : Points 3}
  {A : PairChart C (fourWord 0) p y} {W : WardData p}

private theorem weighted_channel {d : ℕ} (a c : ℂ) (L R U V : Points 3 → Column d)
    (w : Points 3 × ℂ) :
    channel (fourWord 0) p (fun z ↦ a • U z - c • L z) (fun z ↦ a • V z - c • R z) w =
      a • channel (fourWord 0) p U V w - c • channel (fourWord 0) p L R w := by
  rw [← channel_scale, ← channel_scale]
  simp only [channel, smul_sub]
  abel

private theorem collision (hp : p ∈ pairs 4) (hy : y p.1 = y p.2)
    (f : Factorization C (ReferenceGauge.difference F G g b))
    (lattice : Expansion A W F g) (reference : Expansion A W G (b (fourWord 0 p.1))) :
    ReferenceGauge.Collision F G g b f.atlas.length p y := by
  let a := (g : ℂ) ^ 2
  let c := b true * b false
  let L (z : Points 3) := a • reference.L z - c • lattice.L z
  let R (z : Points 3) := a • reference.R z - c • lattice.R z
  have hl : AnalyticAt ℂ L y :=
    (reference.spin.const_smul (c := a)).sub (lattice.spin.const_smul (c := c))
  have hr : AnalyticAt ℂ R y :=
    (reference.residual.const_smul (c := a)).sub (lattice.residual.const_smul (c := c))
  refine ⟨C.dim, L, fun w ↦ R (lifted p w), ?_, ?_, ?_⟩
  · split
    next he =>
      exact ReferenceGauge.Projection.of_series W A.B (coordinate lattice.spin)
        (coordinate reference.spin) A.analytic (A.independent hp hy)
        (lattice.ward he) (reference.ward he)
    next hne =>
      funext z
      simp [L, reference.neutral hne, lattice.neutral hne]
  · have h₀ : lifted p (y, 0) = y := by simp [lifted, hy]
    exact (show ContinuousAt R (lifted p (y, 0)) by rw [h₀]; exact hr.continuousAt).comp
      (analytic_lifted _ _).continuousAt
  · have h := A.length hp f (channel (fourWord 0) p L R) (analytic_channel hp hy hl hr)
    refine (h ?_).mono fun w hw hinj hpow ↦ hw ⟨hinj, hpow⟩
    filter_upwards [lattice.scalar, reference.scalar] with w hf hr'
    intro hw
    unfold ReferenceGauge.difference L R
    rw [hf hw, hr' hw, weighted_channel, pairValue, pairValue, pairValue,
      contract_sub, contract_scale, contract_scale]
    dsimp only [a, c]
    ring

/-- Scalar comparisons give the full weighted atlas, its dilation law, and the
collision data required to identify the product of the reference triples. -/
theorem charts (h : FourComparison F G g b) :
    ∃ A : ChiralAtlas (ReferenceGauge.difference F G g b), A.Dilation (-4 / 15) ∧
      ∀ p ∈ pairs 4, ∀ y, y p.1 = y p.2 → (∀ q ∈ pairs 4, y q.1 = y q.2 → q = p) →
        ReferenceGauge.Collision F G g b A.length p y := by
  obtain ⟨B, ⟨⟨f⟩, hf⟩, ⟨r⟩, hr⟩ := h
  let D : Factorization B.regular (ReferenceGauge.difference F G g b) :=
    (r.scale ((g : ℂ) ^ 2)).sub (f.scale (b true * b false))
  refine ⟨D.atlas, ?_, ?_⟩
  · simpa using D.dilation
  intro p hp y hy hu
  let c : Fusion.Collision 3 := ⟨p, hp, y, hy, hu⟩
  exact collision hp hy D (hf c).some (hr c).some

end FourComparison
end StatMech.ThreeState
