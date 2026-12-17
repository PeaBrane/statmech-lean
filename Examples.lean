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

end Examples
