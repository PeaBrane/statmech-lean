module

public import StatMech.CFT.Six

/-!
The six local branches determine a unique matrix of scalar pairing coefficients.
A full loop preserves precisely the pairings supported on the two neutral doublets
and the two remaining diagonals. This is a local test at the first collision.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech.ThreeState.FourSpin

variable (M N : Matrix (Fin 6) (Fin 6) ℂ)

def sixPairing (ξ : ℂ) := ∑ i, ∑ j, star (six i ξ) * M i j * six j ξ

/-- Distinct Laurent orders, including those inside each neutral doublet, give
independence of all thirty-six products on the conjugate slice. -/
theorem six_independent_pairings
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing M ξ = 0) : ∀ i j, M i j = 0 := by
  refine independent_pairings_of_orders power 3 (by decide) ?_ six_independent M h
  intro i
  obtain ⟨R, hR, _, he⟩ := six_factor i
  have ha : AnalyticAt ℂ R ((0 : ℂ) ^ 15) := by simpa using hR
  exact ⟨fun ξ ↦ R (ξ ^ 15), ha.comp (f := fun ξ : ℂ ↦ ξ ^ 15) (analyticAt_id.fun_pow 15), he⟩

theorem six_pairing_eq_iff :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing M ξ = sixPairing N ξ) ↔ M = N := by
  constructor
  · intro h
    have hz : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing (M - N) ξ = 0 := by
      filter_upwards [h] with ξ hx
      simpa only [sixPairing, Matrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
        using sub_eq_zero.mpr hx
    exact Matrix.ext fun i j ↦ sub_eq_zero.mp (six_independent_pairings (M - N) hz i j)
  · rintro rfl
    exact Eventually.of_forall fun _ ↦ rfl

theorem six_pairing_deck (ξ : ℂ) :
    sixPairing M (deck * ξ) = sixPairing (star (exchange ^ 2) * M * exchange ^ 2) ξ := by
  simp only [sixPairing, six_deck, star_mul, exchange, Matrix.diagonal_pow,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply, Pi.pow_apply, mul_assoc]

/-- Full-loop invariance allows off-diagonal terms only between opposite exchange
eigenvalues. No assumption on positivity or Hermiticity is needed. -/
theorem six_loop_invariant_iff :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing M (deck * ξ) = sixPairing M ξ) ↔
      ∀ i j, M i j ≠ 0 → i = j ∨ Opposite i j := by
  simp_rw [six_pairing_deck]
  exact (six_pairing_eq_iff _ _).trans (exchange_sq_conj_iff M)

end StatMech.ThreeState.FourSpin
