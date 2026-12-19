module

public import StatMech.CFT.FourSymmetry
public import StatMech.CFT.FusionComparison
public import StatMech.CFT.Inversion
public import StatMech.Potts.UnitPair

/-!
# Convergence criterion for the square-lattice three-state Potts spin field

At each mesh the free volume limit exists and determines a positive normalization.
The compactness and inversion estimates are on these concrete numbers. Analytic
inputs are tested only on continuous subsequential limits. The comparison theorem
then removes the subsequence, simultaneously for all separated configurations.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open FourSpin

/-- Local analytic data for identifying the scalar four-spin function. The two
ray limits fix the vacuum coefficient and relate the charged channel to three spins. -/
structure LowPointInput (F : Correlations) : Prop where
  charged : AnalyticOnNhd ℝ (F 4 (fourWord 0)) {x | Function.Injective x}
  kernel : Nonempty (FourKernel F)
  vacuum : Tendsto (fun t : ℝ ↦ (t : ℂ)^4 * fourReduced F 1 ((t : ℂ)^15))
    (𝓝[>] 0) (𝓝 1)
  spin : ∀ g : ℝ, ThreeForm F g →
    Tendsto (fun t : ℝ ↦ (t : ℂ)^2 * fourReduced F 0 ((t : ℂ)^15))
      (𝓝[>] 0) (𝓝 ((g : ℂ)^2))

/-- A fixed crossing normalization works for every possible subsequence. -/
theorem SpinLimit.forms_of_kernel {M : ℕ → SpinMesh} {F : Correlations}
    (h : SpinLimit M F) (hm : MobiusCovariant F) (hc : ContinuousSpins F)
    (h₄ : LowPointInput F) (N : Normalization) : Nonempty (SpinForms F N.amplitude) := by
  obtain ⟨g, u, ht, hu⟩ := h.mobius_forms hm (fun _ ↦ hc _)
  obtain ⟨K⟩ := h₄.kernel
  have ha := FourAnalytic.of_charged h.laws h₄.charged
  have rays : FourCollision F g :=
    ⟨.of_analytic ha, h₄.vacuum, h₄.spin g ht⟩
  let A := hu.expansion h.laws ha (K.toGerm N)
  let f : SpinForms F g := ⟨N, u, ht, hu, hu.toData h.laws A rays⟩
  rw [← (h.reconstruct_low f N).1]
  exact ⟨f⟩

namespace SquareBox

abbrev plane (k : ℕ) := volumeLimit (normalized k)

/-- Cofinal reindexings include subsequences of subsequences. -/
structure Sublimit (F : Correlations) : Prop where
  continuous : ContinuousSpins F
  along : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ MeshLimit (plane ∘ φ) F

variable {F G : Correlations} {N : Normalization} {C : FusionFamily}

theorem Sublimit.unit (h : Sublimit F) : F 2 ![true,false] ![0,1] = 1 := by
  obtain ⟨φ, _, ht⟩ := h.along
  apply tendsto_nhds_unique (ht ![true,false] ![0,1] (Matrix.injective_pair_iff_ne.mpr zero_ne_one))
  simp only [Function.comp_apply, plane, normalized_unit]
  exact tendsto_const_nhds

theorem Sublimit.finite (h : Sublimit F) : ∃ M : ℕ → SpinMesh, SpinLimit M F := by
  obtain ⟨φ, hφ, ht⟩ := h.along
  obtain ⟨R, _, hR⟩ := (exhaustion unitScale unitScale_pos).realize
    (nested unitScale unitScale_pos) hφ ht
  exact ⟨_, hR R (Eventually.of_forall fun _ ↦ le_rfl)⟩

theorem Sublimit.covariant (h : Sublimit F) (he : AsymptoticInversion plane) :
    MobiusCovariant F := by
  obtain ⟨_, hφ, ht⟩ := h.along
  exact mobiusCovariant hφ h.continuous ht he

/-- Two estimates on the normalized infinite-volume spin moments and local
analytic data for the first four insertions. -/
structure PlaneInput : Prop where
  bounds : MeshBounds plane
  inversion : AsymptoticInversion plane
  low : ∀ F, Sublimit F → LowPointInput F

theorem PlaneInput.extract (H : PlaneInput) : ∃ F, Sublimit F := by
  obtain ⟨φ, F, hφ, hc, ht⟩ := H.bounds.extract
  exact ⟨F, hc, φ, hφ.tendsto_atTop, ht⟩

theorem PlaneInput.forms (H : PlaneInput) (h : Sublimit F) (N : Normalization) :
    SpinBase F ∧ Nonempty (SpinForms F N.amplitude) := by
  obtain ⟨_, hf⟩ := h.finite
  have hm : MobiusCovariant F := h.covariant H.inversion
  exact ⟨hf.mobius_base hm h.unit, hf.forms_of_kernel hm h.continuous (H.low F h) N⟩

/-- Once all sublimits agree, the full mesh limit and the finite-volume
approximation follow without any a priori convergence assumption. -/
theorem PlaneInput.converge (H : PlaneInput)
    (unique : ∀ F, Sublimit F → ∀ k, Agree F G k) : IteratedSpinLimit normalized plane G :=
  .of_nested (nested unitScale unitScale_pos)
    (H.bounds.converge G fun φ hφ F hc ht ↦ unique F ⟨hc, φ, hφ, ht⟩)

theorem finite_boxes (h : IteratedSpinLimit normalized plane F) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ,
      (∀ᶠ k in atTop, R k ≤ r k) → SpinLimit (fun k ↦ normalized k (r k)) F :=
  (exhaustion unitScale unitScale_pos).threshold h

/-- Intrinsic version. A common family of right frames with individual
factorizations and Ward expansions gives convergence without a reference model. -/
theorem PlaneInput.scaling_limit (H : PlaneInput) (N : Normalization) (C : FusionFamily)
    (realize : ∀ F, Sublimit F → C.Realizes F N.amplitude) :
    ∃ F, ContinuousSpins F ∧ IteratedSpinLimit normalized plane F ∧
      MobiusCovariant F ∧ SpinBase F ∧ Nonempty (SpinForms F N.amplitude) := by
  obtain ⟨F, hf⟩ := H.extract
  obtain ⟨hb, forms⟩ := H.forms hf N
  refine ⟨F, hf.continuous, H.converge ?_, hf.covariant H.inversion, hb, forms⟩
  intro G hg
  obtain ⟨_, h⟩ := hg.finite
  obtain ⟨_, f⟩ := hf.finite
  obtain ⟨hb', ⟨g⟩⟩ := H.forms hg N
  exact (h.reconstruct_of_fusionFamily (h.pairScaling hb') f.laws hb g forms.some
    N.amplitude_pos.le (realize G hg) (realize F hf)).2.2

end SquareBox
end StatMech.ThreeState
