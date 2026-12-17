module

public import StatMech.Ising.Binary
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! High-temperature expansion of the spin likelihood in binary sign characters. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V]

/-- Spin sum detecting edge sets with trivial character on all cuts. -/
def spinSum (A : Finset E) : ℝ :=
  ∑ σ : V → Bool, ∏ i ∈ A, sign (σ (G.src i) ^^ σ (G.dst i))

theorem xor_eq_one_of_sum_ne_zero (f : (V → Bool) → ℝ)
    (hf : ∀ σ τ, f (fun i ↦ σ i ^^ τ i) = f σ * f τ) (h : ∑ σ, f σ ≠ 0) (σ : V → Bool) :
    f σ = 1 := by
  let s : (V → Bool) → (V → Bool) := fun τ i ↦ σ i ^^ τ i
  have hinv : Function.Involutive s := by
    intro τ
    funext i
    simp [s]
  have heq : f σ * (∑ τ, f τ) = ∑ τ, f τ := by
    rw [mul_sum]
    simp_rw [← hf]
    exact Equiv.sum_comp (hinv.toPerm s) f
  exact mul_right_cancel₀ h (heq.trans (one_mul _).symm)

theorem sum_xor_nonneg (f : (V → Bool) → ℝ)
    (hf : ∀ σ τ, f (fun i ↦ σ i ^^ τ i) = f σ * f τ) : 0 ≤ ∑ σ, f σ := by
  by_cases h : ∑ σ, f σ = 0
  · exact h.ge
  exact sum_nonneg fun σ _ ↦ (xor_eq_one_of_sum_ne_zero f hf h σ).symm ▸ zero_le_one

omit [Fintype V] [DecidableEq V] in
theorem spinChar_xor (A : Finset E) (σ τ : V → Bool) :
    (∏ i ∈ A, sign ((σ (G.src i) ^^ τ (G.src i)) ^^ (σ (G.dst i) ^^ τ (G.dst i)))) =
      (∏ i ∈ A, sign (σ (G.src i) ^^ σ (G.dst i))) *
      (∏ i ∈ A, sign (τ (G.src i) ^^ τ (G.dst i))) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [sign_xor]
  exact mul_mul_mul_comm _ _ _ _

theorem spinSum_nonneg (A : Finset E) : 0 ≤ spinSum G A :=
  sum_xor_nonneg _ (spinChar_xor G A)

variable [Fintype E] [DecidableEq E]

/-- Expand the likelihood as a sum of sign characters indexed by edge subsets. -/
theorem likelihood_expansion (t : E → ℝ) (J : E → Bool) :
    likelihood G t J = ∑ A : Finset E,
      ((∏ i ∈ A, t i) * spinSum G A / 2 ^ Fintype.card E) * (∏ i ∈ A, sign (J i)) := by
  unfold likelihood coin satisfaction
  simp only [prod_div_distrib, add_comm (1 : ℝ) _, Fintype.prod_add, prod_const_one, mul_one]
  simp only [prod_const, card_univ, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp only [spinSum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro σ _
  simp only [sign_xor, prod_mul_distrib]
  ring

end StatMech.Tilt
