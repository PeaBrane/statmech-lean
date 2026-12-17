import StatMech

/-! Regression checks for the finite identities and the analytic boundary cases. -/
open StatMech
open Classical
noncomputable section

namespace Examples

def twoSites : Network Bool Unit := ⟨fun _ => false, fun _ => true⟩

-- Zero bonds leave two singletons. Global charge zero is insufficient.
example : ¬ twoSites.Neutral ∅ ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1] := by
  have h : ¬ twoSites.Linked ∅ false true := by
    intro hxy
    have he := twoSites.eq_of_compatible ∅ (σ := id) (by simp [Network.Compatible]) hxy
    exact Bool.false_ne_true he
  simp [twoSites.neutral_four_three_state, h]

-- In a single cluster both pairings hold, but their union contributes one.
example :
    twoSites.colorMean {()} (spinWord ZMod.stdAddChar
      ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1]) = 1 := by
  have h : twoSites.Linked {()} false true := twoSites.edge_linked {()} (e := ()) (by simp)
  rw [twoSites.conditional_word (ZMod.isPrimitive_stdAddChar 3)]
  simp [twoSites.neutral_four_three_state, h]

-- The affine-line exclusion cannot start at two spins of opposite charge.
example : ThreeState.cost 8 ![false, true] = 0 := by
  norm_num [ThreeState.cost, ThreeState.pair, Fin.sum_univ_succ]

open Filter Topology

-- One can assign zero at a puncture even when the regular values tend to one.
def puncturedOne (z : ℂ) : ℝ := if z = 0 then 0 else 1

example {K d : ℝ} (hg : ∀ᶠ z in cocompact ℂ, puncturedOne z ≤ K * ‖z‖ ^ d) :
    0 ≤ d := by
  refine punctured_exponent_nonneg {0} ?_ ?_ ?_ ⟨1, by simp, by simp [puncturedOne]⟩ hg
  · intro z
    unfold puncturedOne
    split <;> norm_num
  · intro z hz
    simp only [Finset.mem_singleton] at hz
    apply SupportedAt.of_local_norm (g := fun _ => (1 : ℂ))
      (Eventually.of_forall fun _ => differentiableAt_const _)
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [puncturedOne, hw]
  · intro a _
    refine ⟨1, Eventually.of_forall fun w => ?_⟩
    unfold puncturedOne
    split <;> norm_num

-- A pair of parallel cut edges has two distinct odd terms even when both
-- exterior marks read the same spin.
example (t : ℝ) :
    CMR.oddSum (fun _ : Bool => t) (fun _ : Unit => 1)
      (fun _ _ => -1) (fun _ => -1) = 2 * t := by
  have he : (Finset.univ : Finset (Finset Bool)) = {∅, {true}, {false}, {true, false}} := by
    decide
  rw [CMR.oddSum, he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [CMR.moment, CMR.coeff, Nat.odd_iff]
  ring

-- Polarization permits freezing the right variable while the left one moves.
example {n : ℕ} {H : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ} {y : Fin n → ℂ}
    (ha : AnalyticAt ℂ H (y, star y)) (hz : ∀ᶠ z in 𝓝 y, H (z, star z) = 0) :
    ∀ᶠ z in 𝓝 y, H (z, star y) = 0 :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (polarize ha hz)

open ThreeState ThreeState.FourSpin

-- The identity and the weight-three channel are distinct under exchange,
-- but a full turn cannot detect this off-diagonal coefficient.
example : phase 0 ≠ phase 1 ∧
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing (Matrix.single 0 1 1) (deck * ξ) =
      sixPairing (Matrix.single 0 1 1) ξ := by
  refine ⟨phase_injective.ne (by decide), (six_loop_invariant_iff _).mpr ?_⟩
  intro i j h
  simp [Matrix.single_apply] at h
  exact Or.inr (Or.inl ⟨h.1.symm, h.2.symm⟩)

-- An impossible blue cluster has zero contribution before conditioning.
example {I R E Ω : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype E] [Fintype Ω] (A : CMR.Region I R E Ω) (y : Ω → Bool)
    (hi : ∀ σ τ, CMR.inside A.G A.h A.ρ A.o σ τ = 0) : A.overlap y = 0 := by
  simp [CMR.Region.overlap_eq, CMR.Region.common, hi]

-- Vanishing three-point amplitude contradicts the two vacuum limits and crossing.
example (N : Normalization) (u : Values) : IsEmpty (FourData N u 0) := by
  refine ⟨fun D ↦ ?_⟩
  exact N.amplitude_pos.ne (N.identify D le_rfl).1

-- The level-six shift permits the vacuum to energy edge, but the vacuum null excludes it.
example : SpinShift (Kac.label (Kac.emb 0)) (Kac.weight (Kac.emb 2)) ∧
    ¬ Kac.Tests (Kac.emb 0) (Kac.emb 2) := by
  refine ⟨(Kac.step_iff _ _).mp (by decide), fun h ↦ ?_⟩
  exact (show ¬ Generation.SpinEdge 0 2 by decide) h.edge

-- A common three-point functional cannot realize even the reversed extra edge.
example {m : ℂ} (h : Kac.PrimaryCoefficient (Kac.emb 2) (Kac.emb 0) m) : m = 0 := by
  by_contra hn
  exact (show ¬ Generation.SpinEdge 2 0 by decide) (h.tests hn).edge

end Examples
