module

public import StatMech.Potts.PairLower.Symmetric
public import StatMech.Potts.StoppedCovariance
import Mathlib.Tactic.Linarith

/-!
# Two lower bounds for a finite neutral pair with opposite spectators

A stopped FK exploration passes the conditional wiring gain to the original
spin covariance. A fixed orientation loses the disjoint-arms error. Summing
over the two orientations absorbs that error into the FK remainders.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.ThreeState.SpinMesh

variable (M : SpinMesh) {s : Fin 2 → Bool} {x y : ℂ} {z : Fin 2 → ℂ} {outer boost err : ℝ}

/-- The gain left after discarding connections that require the new wiring. -/
theorem pair_covariance_lower (h : M.PairLower s x y z outer boost err) (he : err ≤ boost) :
    outer * (boost - err) / 2 ≤ M.covariance (M.linked x y) (M.balanced s z) := by
  obtain ⟨hs, T, hT, ht⟩ := h
  rw [M.pair s z hs]
  refine le_trans ?_ (M.covariance_stopped T (M.linked_mono x y)
    (M.linked_mono (z 0) (z 1)) ((boost - err) / 2) ?_)
  · rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left hT (div_nonneg (sub_nonneg.mpr he) (by norm_num))
  intro H hg hp
  obtain ⟨hw, d, f, a, hu, ⟨hc⟩⟩ := ht H hg hp
  rw [M.disjointArms_eq] at hw
  exact (M.joinedHistory_spec z H hp).lower_three_sub he (hu.trans hc.lower) hw

/-- The finite contribution with a fixed choice of the two marked charges. -/
theorem centeredFK_lower (b : Bool) (h : M.PairLower s x y z outer boost err)
    (he : err ≤ boost) :
    M.scale ^ 4 * (outer * (boost - err) / 2) ≤ M.centeredFK b s x y z := by
  have hcov := M.pair_covariance_lower h he
  exact mul_le_mul_of_nonneg_left
    (hcov.trans (le_add_of_nonneg_right (M.event_nonneg _ _))) (pow_nonneg M.pos.le 4)

/-- Keeping both orientations captures the full conditional gain. -/
theorem pair_covariance_add_lower (h : M.PairBoost s x y z outer boost) (hb : 0 ≤ boost) :
    outer * boost ≤ 2 * M.covariance (M.linked x y) (M.balanced s z) +
      M.event 0 (M.disjointArms x y z) := by
  obtain ⟨hs, T, hT, ht⟩ := h
  rw [M.pair s z hs]
  have hstop := M.covariance_stopped_add T (M.linked_mono x y) (M.linked_mono (z 0) (z 1))
    (M.disjointArms x y z) (1 / 2) (by norm_num) (boost / 2) (by
      intro H hg hp
      obtain ⟨_, d, f, a, hu, ⟨hc⟩⟩ := ht H hg hp
      have hlo := hu.trans hc.lower
      have hprod := mul_nonneg (Wiring.event_nonneg (M.history H hp) (M.linked (z 0) (z 1)))
        (hb.trans hlo)
      have hg := (M.joinedHistory_spec z H hp).gain
        (fun A hA ↦ (M.wiredPair_iff x y z A).mpr (.inl hA)) (M.wiredPair_of_linked x y z)
      rw [← M.disjointArms_eq] at hg
      change boost / 2 ≤ Wiring.cov (M.history H hp) (M.linked x y) (M.linked (z 0) (z 1)) +
        (1 / 2) * Wiring.event (M.history H hp) (M.disjointArms x y z)
      linarith)
  linarith [mul_le_mul_of_nonneg_right hT hb]

/-- Sum the two orientations before taking any limit. No four-arm bound occurs. -/
theorem centeredFK_add_lower (h : M.PairBoost s x y z outer boost) (hb : 0 ≤ boost) :
    M.scale ^ 4 * (outer * boost) ≤ M.centeredFK true s x y z + M.centeredFK false s x y z := by
  have hcov := M.pair_covariance_add_lower h hb
  have hr := M.disjointArms_event x y z s h.1
  unfold centeredFK
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.pos.le 4)
  linarith

end StatMech.ThreeState.SpinMesh
