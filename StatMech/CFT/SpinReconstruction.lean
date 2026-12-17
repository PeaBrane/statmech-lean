module

public import StatMech.CFT.FourPointModel
public import StatMech.CFT.SpinIdentification
public import StatMech.CFT.ExchangePath
public import StatMech.Potts.Exhaustion

/-!
# Reconstruction from discrete spin limits and local analytic data

The canonical four-point solution exists independently of the lattice.
The application to a discrete sequence requires scaling limits and local
physical inputs. No equality of three-point couplings, four-point functions,
path bases or higher correlations is assumed.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix
namespace StatMech.ThreeState
namespace FourSpin

variable {N : Normalization} {u v : Values} {g g' : ℝ}

/-- A change of channel normalization preserves every scalar law. -/
def FourData.rebase (D : FourData N u g) (P : Normalization) : FourData P u g := by
  let L : Pairing := Matrix.diagonal fun i ↦ N.d i / P.d i
  have he (x : Paths) : L *ᵥ (fun i ↦ P.d i * x i) = (fun i ↦ N.d i * x i) := by
    funext i
    dsimp [L]
    rw [Matrix.mulVec_diagonal, ← mul_assoc, div_mul_cancel₀ _ (P.nz i)]
  have hl (ξ : ℂ) : L *ᵥ P.lifted ξ = N.lifted ξ := he (fun i ↦ six i ξ)
  have hc (z : ℂ) : L *ᵥ P.column z = N.column z := he (modes z)
  refine ⟨fun i ↦ star L * D.M i * L, ?_, ?_, D.reflect, ?_, ?_⟩
  · intro i z hz
    rw [← evaluate_pull, hc, D.expand i z hz]
  · intro i
    filter_upwards [D.exchange i] with ξ hx
    rw [← evaluate_pull, ← evaluate_pull, Matrix.mulVec_smul, hl, hl, hx]
  · intro i
    simpa only [← evaluate_pull L, hl] using D.vacuum i
  · simpa only [← evaluate_pull L, hl] using D.spin

theorem solution_unique (N P : Normalization) :
    N.amplitude = P.amplitude ∧ ∀ i z, z ∈ lens → N.solution i z = P.solution i z :=
  P.identify (N.model.rebase P) N.amplitude_pos.le

/-- Both exchanges along explicit midpoint paths, in one normalization.
The second path uses the local coordinate w = 1-z. -/
theorem Normalization.path_exchanges (P : Normalization) :
    ∀ᶠ ξ in 𝓝[≠] (0:ℂ),
      (∀ t ∈ Set.Icc (0:ℝ) 1, ExchangePath.Regular ξ t) ∧
      (let f := fun t : ℂ ↦ P.d * ExchangePath.values ξ t
       f 0 = P.lifted ξ ∧ f 1 = first (f 0) ∧
       Concrete.H (f 0) = P.aroundOne ξ ∧
       Concrete.H (f 1) = Concrete.T (Concrete.H (f 0))) := by
  filter_upwards [six_exchange_path, six_exchange_endpoints] with ξ ht he
  refine ⟨ht, ?_⟩
  dsimp only
  have h : P.d * ExchangePath.values ξ 1 = first (P.d * ExchangePath.values ξ 0) := by
    rw [he.2]
    funext i
    simp only [Pi.mul_apply, first_apply]
    ring
  refine ⟨by rw [he.1]; rfl, h, by rw [he.1]; rfl, ?_⟩
  rw [h, Concrete.T_apply, Concrete.H_involutive]

end FourSpin
open FourSpin

/-- A three-point primary form and scalar four-point data in any one
channel normalization. The choice need not agree between two theories. -/
structure SpinForms (F : Correlations) (g : ℝ) where
  N : Normalization
  u : Values
  three : ThreeForm F g
  four : FourForm FourCharts.primary F u
  data : FourData N u g

variable {F G : Correlations} {g g' : ℝ} {M : ℕ → SpinMesh}

/-- The input coupling and the full reduced functions are fixed relative
to *any* of the unitary normalizations constructed by analytic crossing. -/
theorem SpinLimit.reconstruct_low (h : SpinLimit M F) (f : SpinForms F g) (P : Normalization) :
    g = P.amplitude ∧ 0 < g ∧ ∀ i z, z ∈ lens → f.u i z = P.solution i z := by
  obtain ⟨he, hu⟩ := P.identify (f.data.rebase P) (h.amplitude_nonneg f.three)
  exact ⟨he, he.symm ▸ P.amplitude_pos, hu⟩

/-- All separated correlations, starting from one sequence of finite
Potts networks. The four-point comparison and sign are proved here. -/
theorem SpinLimit.reconstruct (h : SpinLimit M F) (hp : PairScaling M)
    (hg : SpinLaws G) (hb : SpinBase G) (hf : SpinForms F g) (hr : SpinForms G g')
    (hpos : 0 ≤ g') (charts : HigherFusion F G g) :
    g = g' ∧ 0 < g ∧ ∀ k, Agree F G k := by
  obtain ⟨hs, hu⟩ := hf.data.unique (hr.data.rebase hf.N)
  exact ⟨h.amplitude_eq hf.three hpos hs, (h.reconstruct_low hf hf.N).2.1,
    h.identify hp hg hb hf.three hr.three hpos hs hf.four hr.four hu charts⟩

/-- The iterated volume and mesh limits suffice. Pair normalization of
the limiting theory replaces a separate FK connectivity limit hypothesis. -/
theorem SpinExhaustion.reconstruct {L : ℕ → ℕ → SpinMesh} {B : ℕ → Correlations}
    (W : SpinExhaustion L) (ht : IteratedSpinLimit L B F) (hb : SpinBase F)
    (hg : SpinLaws G) (hb' : SpinBase G) (hf : SpinForms F g) (hr : SpinForms G g')
    (hpos : 0 ≤ g') (charts : HigherFusion F G g) :
    g = g' ∧ 0 < g ∧ ∀ k, Agree F G k := by
  obtain ⟨_, _, h, hp⟩ := W.diagonal ht hb
  exact h.reconstruct hp hg hb' hf hr hpos charts

end StatMech.ThreeState
