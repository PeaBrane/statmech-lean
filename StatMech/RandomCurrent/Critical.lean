module

public import StatMech.RandomCurrent.Transition
public import StatMech.RandomCurrent.HighTempBox
public import StatMech.RandomCurrent.Monotonicity

/-!
# Continuity at the critical point of the cubic Ising model

Nearest-neighbor couplings are one. Each neighbor outside the cube contributes a fixed
plus spin. The inverse temperature is the coefficient of each unordered spin product.
The critical point is the infimum of positive inverse temperatures at which the plus
magnetization is strictly positive.
-/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace StatMech.RandomCurrent.Box

theorem criticalBeta_pos : 0 < criticalBeta := by
  obtain ⟨ε, hε, hz⟩ := exists_high_temp_interval
  refine hε.trans_le (le_csInf ordered_nonempty ?_)
  intro b hb
  exact le_of_not_gt fun h => hb.2.ne' (hz b ⟨hb.1, h⟩)

theorem criticalBeta_le : criticalBeta ≤ 2 * NearestNeighbor.green (0 : Site) :=
  upper_of_zero_below criticalBeta_pos zero_below_critical

/-- ADCS (1.12) at criticality, over all finite sets of sites. -/
theorem critical_vanishing : Vanishing (envelope criticalBeta) :=
  vanishing_at_transition criticalBeta_pos zero_below_critical

/-- The spontaneous magnetization is zero at the critical point. -/
theorem critical_magnetization : spontaneous criticalBeta = 0 :=
  spontaneous_eq_zero_of_vanishing criticalBeta_pos critical_vanishing

/-- In particular there is no jump when approaching from the ordered side. -/
theorem continuousAt_critical : ContinuousAt spontaneous criticalBeta :=
  continuousAt_of_zero criticalBeta_pos critical_magnetization

/-- The plus-boundary magnetization at the origin tends to zero through odd cubes. -/
theorem critical_center :
    Tendsto (fun n => magnetization criticalBeta (center n)) atTop (𝓝 0) := by
  rw [← critical_magnetization]
  exact tendsto_center criticalBeta_pos.le

theorem ordered_iff (β : ℝ) : β ∈ ordered ↔ criticalBeta < β := by
  constructor
  · intro h
    refine lt_of_le_of_ne (csInf_le ordered_bddBelow h) ?_
    rintro rfl
    exact h.2.ne' critical_magnetization
  · intro h
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt ordered_nonempty h
    have hβ := criticalBeta_pos.trans h
    exact ⟨hβ, hb.2.trans_le (spontaneous_monotoneOn hb.1.le hβ.le hlt.le)⟩

/-- Thermodynamic statement with the finite Gibbs expectation written out. -/
theorem critical_ising :
    0 < criticalBeta ∧ (∀ β, β ∈ ordered ↔ criticalBeta < β) ∧
    ContinuousAt spontaneous criticalBeta ∧ spontaneous criticalBeta = 0 ∧
    Tendsto (fun n => expectation criticalBeta (field (2*n+1) criticalBeta)
      (fun σ => spin (σ (center n)))) atTop (𝓝 0) := by
  refine ⟨criticalBeta_pos, ordered_iff, continuousAt_critical, critical_magnetization, ?_⟩
  simpa only [magnetization_eq_expectation] using critical_center

end StatMech.RandomCurrent.Box
