module

public import StatMech.Ising.LeeYang.Polydisc

/-!
# The Lee–Yang circle theorem

Complementing the set of variables conjugates the coefficients, so the zeros of the polynomial in
one variable are symmetric under inversion in the unit circle.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace StatMech.LeeYang

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Circle

theorem conj_coeff {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y)) (X : Finset V) :
    conj (∏ x ∈ X, ∏ y ∈ Xᶜ, A x y) = ∏ x ∈ Xᶜ, ∏ y ∈ Xᶜᶜ, A x y := by
  rw [compl_compl, prod_comm, map_prod]
  simp only [map_prod, ← hA]

/-- The polynomial has no zero inside the unit circle. -/
theorem sum_pow_ne_zero {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑ X : Finset V, z ^ #X * ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y ≠ 0 := by
  simpa only [prod_const] using sum_prod_ne_zero hA h1 (z := fun _ ↦ z) fun _ ↦ hz

/-- The value at `z` is `z ^ |V|` times the conjugate of the value at the reflected point. -/
theorem sum_pow_eq {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y)) {z : ℂ} (hz : z ≠ 0) :
    ∑ X : Finset V, z ^ #X * ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y =
      z ^ Fintype.card V *
        conj (∑ X : Finset V, (conj z)⁻¹ ^ #X * ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y) := by
  rw [map_sum, mul_sum]
  refine (Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun X ↦ ?_).symm
  rw [map_mul, conj_coeff hA, Function.Involutive.coe_toPerm, ← card_add_card_compl X, pow_add]
  simp only [map_pow, map_inv₀, Complex.conj_conj, inv_pow]
  field_simp

end Circle

/-- **Circle theorem.** With equal arguments all zeros lie on the unit circle. -/
theorem norm_eq_one_of_sum_eq_zero {A : V → V → ℂ} (hA : ∀ x y, A y x = starRingEnd ℂ (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) {z : ℂ}
    (hz : ∑ X : Finset V, z ^ #X * ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y = 0) : ‖z‖ = 1 := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ Circle.sum_pow_ne_zero hA h1 h hz)
  have h0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
  rw [Circle.sum_pow_eq hA h0, mul_eq_zero, map_eq_zero] at hz
  refine Circle.sum_pow_ne_zero hA h1 ?_ (hz.resolve_left (pow_ne_zero _ h0))
  rw [norm_inv, Complex.norm_conj]
  exact inv_lt_one_of_one_lt₀ h

end StatMech.LeeYang
