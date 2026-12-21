module

public import StatMech.Potts.ArmDilation
public import StatMech.Potts.FixedCentres
public import StatMech.Potts.JointBounds
public import StatMech.Potts.LawHits
public import StatMech.Potts.SeparatedLimit

/-!
# From local FK comparisons to the charged three-state spin hierarchy

The inputs are tests on annuli, marked balls and their pole-free images.
All lattice probabilities here come from the same free square exhaustion.
This result concerns separated insertions. No law of a continuum random field
or identification of its local algebra is included.
-/
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

namespace BallData

/-- Local inputs for the T5–T6 route. Neither the limit of a point observable
nor its amplitude is an input. The exponent occurs in the lattice log slope. -/
structure LocalInput (D : BallData) : Prop where
  annuli : AnnularInput D.p (2/15)
  centres : D.FixedCentres
  marks : D.LocalFactors
  mono : ∀ {n : ℕ} (B : Setoid (Fin n)), Monotone (D.Y B)
  image : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ m : Mobius, (∀ i, m.denom (x i) ≠ 0) →
    ∀ᶠ j in atTop, (∀ i, ∀ w ∈ Metric.ball (x i) (D.ρ j), m.denom w ≠ 0) →
      D.Y B (fun i ↦ m.apply '' Metric.ball (x i) (D.ρ j)) = D.hits B x (fun _ ↦ D.ρ j)

namespace LocalInput

variable {D : BallData} (h : D.LocalInput)
include h

theorem estimates : D.Estimates where
  arm_pos := h.annuli.arm_pos D.small
  arm := h.annuli.arm D.small
  ratio s hs := (h.annuli.ratio s hs).comp D.small
  fixedBall := h.centres.fixedBall
  factor := SingleMark.factor (LocalFactors.singleMark h.marks)
  mono := h.mono
  image := h.image

/-- Existence, uniqueness off the diagonals, positive charged triples and actual
lattice sums with continuum area weights, all with the same pair normalization. -/
theorem square_limit :
    ∃ F, SeparatedLimit F ∧ ChargedTest F ∧
      (∀ G k, Tendsto k atTop atTop → MeshLimit (unitPlane ∘ k) G → ∀ n, Agree F G n) ∧
      (∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ,
        (∀ᶠ k in atTop, R k ≤ r k) → SpinLimit (fun k ↦ normalized k (r k)) F) ∧
      ∀ {n : ℕ} (s : Fin n → Bool) {K : Set (Fin n → ℂ)}, IsCompact K →
        K ⊆ {x | Function.Injective x} → ∀ w : (Fin n → ℂ) → ℂ,
        Continuous w → Function.support w ⊆ K →
        let term := fun (k : ℕ) (p : Fin n → ℤ × ℤ) ↦ (1 / (k + 1 : ℝ)) ^ (2 * n) •
          (w (squarePoint k ∘ p) * unitPlane k n s (squarePoint k ∘ p))
        (∀ k, Summable (term k)) ∧
          Tendsto (fun k ↦ ∑' p, term k p) atTop (𝓝 (∫ x, w x * F n s x)) := by
  have H := h.estimates.separated
  refine ⟨_, H, H.charged, fun _ _ hk ↦ H.unique hk, H.finite_boxes, ?_⟩
  intro n s K hK hsep w hw hwK
  exact h.estimates.armInput.normalized_lattice_sums s hK hsep hw hwK

end LocalInput
end BallData
end StatMech.ThreeState.SquareBox
