module

public import StatMech.Potts.BallScaling
public import StatMech.Potts.MovingMesh

/-!
# The separated-spin conclusion of the ball estimates

The correlation functions are determined only off the diagonals. All comparisons
below have this scope. A law on distributions would need control near collisions.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

abbrev unitPlane (k : ℕ) := volumeLimit (normalized k)

/-- One hierarchy on the plane, in exact conjugate unit-pair normalization. -/
structure SeparatedLimit (F : Correlations) : Prop where
  volume_mesh : IteratedSpinLimit normalized unitPlane F
  moving : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ p : ℕ → Fin n → ℤ × ℤ,
    Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x) →
    Tendsto (fun j ↦ unitPlane (k j) n s (squarePoint (k j) ∘ p j)) atTop (𝓝 (F n s x))
  compact : ∀ {n : ℕ} (s : Fin n → Bool) (K : Set (Fin n → ℂ)), IsCompact K →
    K ⊆ {x | Function.Injective x} →
    TendstoUniformlyOn (fun k ↦ unitPlane k n s) (F n s) atTop K
  continuous : ContinuousSpins F
  covariant : MobiusCovariant F
  laws : SpinLaws F
  unit : F 2 ![true,false] ![0,1] = 1
  pair : ∀ x y : ℂ, x ≠ y → F 2 ![true,false] ![x,y] = ↑(‖x - y‖ ^ ((-4 : ℝ) / 15))
  triple : ∃ g : ℝ, 0 < g ∧ ThreeForm F g
  real : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    ↑(F n s x).re = F n s x
  positive : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    (0 < (F n s x).re ↔ ∑ i, clock (s i) = 0)

/-- Every cofinal pointwise limit has the same separated values, including
sublimits obtained without moving-site or regularity hypotheses. -/
theorem SeparatedLimit.unique {F G : Correlations} (h : SeparatedLimit F) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hg : MeshLimit (unitPlane ∘ k) G) : ∀ n, Agree F G n :=
  fun _ s x hx ↦ tendsto_nhds_unique ((h.volume_mesh.mesh s x hx).comp hk) (hg s x hx)

theorem SeparatedLimit.finite_boxes {F : Correlations} (h : SeparatedLimit F) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ r : ℕ → ℕ,
      (∀ᶠ k in atTop, R k ≤ r k) → SpinLimit (fun k ↦ normalized k (r k)) F :=
  (exhaustion unitScale unitScale_pos).threshold h.volume_mesh

/-- This rules out scalar spin-flip symmetry and domination of the all-plus
six-point moment by sums of products of all-plus pairs. -/
def ChargedTest (F : Correlations) : Prop :=
  (∀ x : Fin 2 → ℂ, Function.Injective x → F 2 (fun _ ↦ true) x = 0) ∧
  (∀ x : Fin 3 → ℂ, Function.Injective x → 0 < (F 3 (fun _ ↦ true) x).re) ∧
  (∀ x : Fin 6 → ℂ, Function.Injective x → 0 < (F 6 (fun _ ↦ true) x).re)

private theorem charged_test {F : Correlations} (hl : SpinLaws F)
    (hp : ∀ {n : ℕ} (x : Fin n → ℂ), Function.Injective x →
      (∑ _i : Fin n, clock true) = 0 → 0 < (F n (fun _ ↦ true) x).re) :
    ChargedTest F := by
  refine ⟨fun x hx ↦ hl.selection _ hx ?_, fun x hx ↦ hp x hx ?_, fun x hx ↦ hp x hx ?_⟩
  all_goals simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; decide

theorem unitPlane_charged (k : ℕ) : ChargedTest (unitPlane k) :=
  charged_test (SpinLimit.laws (nested unitScale unitScale_pos k).spinLimit)
    fun x _ ↦ (volume_pos_iff unitScale unitScale_pos k _ x).mpr

theorem SeparatedLimit.charged {F : Correlations} (h : SeparatedLimit F) : ChargedTest F :=
  charged_test h.laws fun x hx ↦ (h.positive _ x hx).mpr

namespace BallData.Estimates
variable {D : BallData} (H : D.Estimates)
include H

theorem separated : SeparatedLimit H.armInput.F := by
  let A := H.armInput
  obtain ⟨_, hm⟩ := A.finite
  have hu := continuum_unit A.limit
  refine ⟨A.limit, A.normalized_point, A.normalized_uniform_on_compact, A.continuous,
    A.covariant, A.laws, hu, ?_, ⟨A.K, A.K_pos, A.triple⟩, fun s _ hx ↦ hm.real s hx, ?_⟩
  · intro x y hxy
    rw [MobiusCovariant.two A.covariant _ _ _ hxy, hu, mul_one]
  intro n s x hx
  constructor
  · intro hpos
    by_contra hn
    rw [A.laws.selection s hx hn, Complex.zero_re] at hpos
    exact (lt_irrefl _) hpos
  intro hs
  rw [A.F_eq, Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr A.C₂_pos)) _)
    (H.scaling.neutral_pos euclideanArm_pos s hs hx)

/-- The conclusion uses no prescribed spin hierarchy or prescribed amplitudes.
The seven inputs are geometric and probabilistic estimates on the FK events. -/
theorem spin_limit :
    ∃ F, SeparatedLimit F ∧ ChargedTest F ∧
      ∀ G k, Tendsto k atTop atTop → MeshLimit (unitPlane ∘ k) G → ∀ n, Agree F G n :=
  ⟨_, H.separated, H.separated.charged, fun _ _ hk ↦ H.separated.unique hk⟩

end BallData.Estimates
end StatMech.ThreeState.SquareBox
