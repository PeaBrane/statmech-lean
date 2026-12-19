module

public import StatMech.Analysis.AsymptoticCompactness
public import StatMech.Potts.VolumeLimit
import Mathlib.Topology.Instances.Complex

/-!
# From estimates on free box limits to one continuum hierarchy

All charge words and all orders share one subsequence. The limiting functions are
continuous off the diagonals even when each mesh uses discontinuous rounding.
The final convergence criterion tests only subsequential limits of the actual boxes.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

/-- Each observation consists of an order, a charge word and distinct marked points. -/
abbrev Observation := Σ n : ℕ, (Fin n → Bool) × {x : Fin n → ℂ // Function.Injective x}

def observe (F : Correlations) (p : Observation) := F p.1 p.2.1 p.2.2.val

def ContinuousSpins (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool), ContinuousOn (F n s) {x | Function.Injective x}

/-- A pointwise bound can depend on the entire tuple. Nearby observations need
only become close after a cutoff depending on both observations. -/
structure MeshBounds (B : ℕ → Correlations) : Prop where
  bound : ∀ p, ∃ C : ℝ, ∀ k, ‖observe (B k) p‖ ≤ C
  oscillation : SmallOscillation (observe ∘ B)

def MeshLimit (B : ℕ → Correlations) (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    Tendsto (fun k ↦ B k n s x) atTop (𝓝 (F n s x))

namespace MeshBounds

variable {B : ℕ → Correlations} {F : Correlations} {φ : ℕ → ℕ}

theorem comp (h : MeshBounds B) (hφ : Tendsto φ atTop atTop) : MeshBounds (B ∘ φ) where
  bound p := by
    obtain ⟨C, hC⟩ := h.bound p
    exact ⟨C, fun k ↦ hC (φ k)⟩
  oscillation := h.oscillation.comp hφ

theorem extract (h : MeshBounds B) :
    ∃ (φ : ℕ → ℕ) (F : Correlations), StrictMono φ ∧ ContinuousSpins F ∧
      MeshLimit (B ∘ φ) F := by
  classical
  obtain ⟨φ, g, hφ, hg, ht⟩ := h.oscillation.extract (fun p ↦ by
    obtain ⟨C, hC⟩ := h.bound p
    exact ⟨_, isCompact_closedBall (0 : ℂ) C, fun k ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right, Function.comp_apply] using hC k⟩)
  let F : Correlations := fun n s x ↦ if hx : Function.Injective x then g ⟨n, s, x, hx⟩ else 0
  refine ⟨φ, F, hφ, ?_, ?_⟩
  · intro n s
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun x : {x : Fin n → ℂ // Function.Injective x} ↦
        g ⟨n, s, x⟩) :=
      hg.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))
    exact hc.congr (fun x ↦ by simp [F, x.property])
  · intro n s x hx
    simpa only [F, dite_eq_left hx, Function.comp_apply, observe] using ht ⟨n, s, x, hx⟩

/-- A common value on every extracted hierarchy gives convergence of the
original family, with no choice of subsequence in the conclusion. -/
theorem converge (h : MeshBounds B) (G : Correlations)
    (unique : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ F : Correlations,
      ContinuousSpins F → MeshLimit (B ∘ φ) F → ∀ n, Agree F G n) :
    MeshLimit B G := by
  intro n s x hx
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨ψ, F, hψ, hc, ht⟩ := (h.comp hφ).extract
  refine ⟨ψ, ?_⟩
  rw [← unique (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) F hc ht n s x hx]
  exact ht s x hx

end MeshBounds

variable {M : ℕ → ℕ → SpinMesh} {B : ℕ → Correlations} {F : Correlations}

def SpinExhaustion.reindex (W : SpinExhaustion M) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    SpinExhaustion (M ∘ φ) where
  snap := W.snap ∘ φ
  window := W.window ∘ φ
  covers z := hφ.eventually (W.covers z)
  stable k := W.stable (φ k)

/-- Realize any subsequential continuum limit by one sequence of finite boxes.
The radii can be increased past the threshold without changing the limit. -/
theorem SpinExhaustion.realize (W : SpinExhaustion M) (nested : ∀ k, NestedSpinMeshes (M k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : MeshLimit (fun k ↦ volumeLimit (M (φ k))) F) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ,
      (∀ᶠ k in atTop, R k ≤ r k) → SpinLimit (fun k ↦ M (φ k) (r k)) F :=
  (W.reindex hφ).threshold (IteratedSpinLimit.of_nested (fun k ↦ nested (φ k)) h)

end StatMech.ThreeState
