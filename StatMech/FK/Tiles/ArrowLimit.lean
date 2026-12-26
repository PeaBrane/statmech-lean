module

public import StatMech.FK.Tiles.ChartLifts
public import StatMech.FK.Tiles.CylinderBounds
public import StatMech.FK.Tiles.ArrowBound
import Mathlib.Algebra.BigOperators.Field

/-!
# Fixed-mesh limits of finite diagrams

For every fixed, finitely supported drawing on growing even square tori, the
normalized arrow sum converges to the integral of its finite-trace reading.
The assumptions on the reference law are free and wired bounds with a common
limit, exponential passage tails on the seam patches, and almost sure finiteness
of plane strands. No convergence of a decorated observable is assumed.

These are unprojected arrow sums. An identification of the resulting plane
insertions with a particular transfer operator or spin sector is separate.
-/

@[expose] public section
noncomputable section
open Filter Finset Real Topology MeasureTheory
namespace StatMech.Tiles.PlaneTrace
open LocalLaw Diagram

variable {lam : ℝ} {L : ℕ → ℕ} [∀ k, NeZero (L k)] {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Reference-law hypotheses at fixed mesh. -/
structure ReferenceLaw (lam : ℝ) (L : ℕ → ℕ) [∀ k, NeZero (L k)] (μ : Measure Plane) where
  grows : Tendsto L atTop atTop
  even : ∀ k, Even (L k)
  pos : 0 < lam
  upper : lam ≤ π / 3
  bounds : FreeWiredLimit atTop L lam even μ
  constant : ℝ
  nonneg : 0 ≤ constant
  tails : ∀ᶠ k in atTop, SeamTails lam constant (even k)
  finite : ∀ᵐ ω ∂μ, ∀ p, (component ω p).Finite

variable (H : ReferenceLaw lam L μ) {D : ∀ k, Diagram (L k)} {F : Finset Port}

/-- The plane reading, defined by the finite loops containing the insertion. -/
def ReferenceLaw.read (h : FixedData D F) : Plane → ℂ :=
  (consistency H.grows H.even H.pos H.upper h.support h.agree).value

/-- Fixed-mesh convergence of a single finite insertion. -/
theorem ReferenceLaw.tendsto (h : FixedData D F) :
    Tendsto (fun k ↦ (D k).value lam / (empty (L k)).value lam)
      atTop (𝓝 (∫ ω, H.read h ω ∂μ)) := by
  let T := consistency H.grows H.even H.pos H.upper h.support h.agree
  have hfk := H.bounds.transfer_inputs H.grows
  have hμ : Converges atTop L
      (fun k ↦ mean (arrowLaw (L k) H.pos H.upper).prob) (fun f ↦ ∫ ω, f ω ∂μ) := by
    intro f hf
    simp_rw [arrowLaw_prob (H.even _) H.pos H.upper]
    exact hfk.1.empty_arrow H.pos H.upper H.grows hfk.2 H.nonneg H.tails f hf
  have hc : ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, T.success r (pattern (box r) ω) := by
    filter_upwards [H.finite] with ω hω using eventually_closes (F := F) fun p _ ↦ hω p
  have hb : ∀ᶠ k in atTop, ∀ σ, ‖(D k).arrowInsertion lam σ‖ ≤
      (2 * max 1 ((2 * sin lam) ^ (-(1/2) : ℝ))) ^ F.card := by
    filter_upwards [h.support] with k hk σ
    exact norm_arrowInsertion_le_of_card_le (H.even k) H.pos H.upper hk card_image_le σ
  exact (T.tendsto (P := fun k ↦ arrowLaw (L k) H.pos H.upper) hμ hc (by positivity) hb).congr'
    (Eventually.of_forall fun k ↦ mean_arrowInsertion _ (H.even k) H.pos H.upper)

/-- An ordered list of terms up to permutation, fixed at one mesh. -/
structure FixedSum (N : ∀ k, Comb (L k)) where
  size : ℕ
  coeff : Fin size → ℂ
  term : Fin size → ∀ k, Diagram (L k)
  ports : Fin size → Finset Port
  fixed : ∀ i, FixedData (term i) (ports i)
  terms : ∀ᶠ k in atTop, (N k).Perm (List.ofFn fun i ↦ (coeff i, term i k))

variable {N : ∀ k, Comb (L k)}

/-- The same linear combination of the integral readings. -/
def ReferenceLaw.total (s : FixedSum N) :=
  ∑ i, s.coeff i * ∫ ω, H.read (s.fixed i) ω ∂μ

theorem ReferenceLaw.tendsto_total (s : FixedSum N) :
    Tendsto (fun k ↦ Comb.value lam (N k) / (empty (L k)).value lam) atTop (𝓝 (H.total s)) := by
  refine (tendsto_finsetSum Finset.univ (fun i _ ↦
    (H.tendsto (s.fixed i)).const_mul (s.coeff i))).congr' ?_
  filter_upwards [s.terms] with k hk
  rw [Comb.value, (hk.map _).sum_eq]
  simp only [List.map_ofFn, Function.comp_apply, List.sum_ofFn, Finset.sum_div, mul_div_assoc]

variable {seq : ℕ → TorusStencil} {R : Routes}

/-- All eight concrete limits and hence the mixed numerator follow without
any additional local success or insertion estimates. -/
theorem Routes.Projects.root_limit (h : R.Projects seq)
    (H : ReferenceLaw lam (fun k ↦ ((seq k).M : ℕ)) μ)
    (hd : FixedData (fun k ↦ (seq k).D) F) :
    Tendsto (fun k ↦ (seq k).root lam / (empty (seq k).M).value lam) atTop
      (𝓝 (TorusStencil.eight fun e i j ↦ ∫ ω, H.read (h.inserted H.grows hd lam e i j) ω ∂μ)) := by
  simp_rw [TorusStencil.root_div]
  unfold TorusStencil.eight
  exact tendsto_finsetSum _ fun e _ ↦ tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ (H.tendsto (h.inserted H.grows hd lam e i j)).const_mul _

end StatMech.Tiles.PlaneTrace
