module

public import StatMech.Ising.Tilt

/-! Relate physical Gibbs averages tilted by powers of the partition function to the
binary likelihood. The positive normalization is independent of the disorder. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E]

private theorem exp_sign (x : ℝ) (b : Bool) :
    exp (x * sign b) = 2 * cosh x * coin (tanh x) b := by
  rw [coin, tanh_eq_sinh_div_cosh, ← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero,
    mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (cosh_pos x).ne']
  cases b <;> simp [sign, cosh_add_sinh, ← sub_eq_add_neg, cosh_sub_sinh]

private def prefactor (β : ℝ) (a : E → ℝ) := ∏ e, 2 * cosh (β * a e)

private theorem prefactor_pos (β : ℝ) (a : E → ℝ) : 0 < prefactor β a :=
  prod_pos fun _ _ ↦ mul_pos two_pos (cosh_pos _)

private theorem spins_mass (β : ℝ) (a : E → ℝ) (J : E → Bool) (σ : V → Bool) :
    (spins G β a J).mass σ =
      prefactor β a * ∏ e, coin (bias β a e) (satisfaction G J σ e) := by
  simp only [spins, Weight.gibbs, mul_sum, exp_sum, prefactor, bias, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ by rw [← mul_assoc, exp_sign]

private theorem spins_total (β : ℝ) (a : E → ℝ) (J : E → Bool) :
    (spins G β a J).total = prefactor β a * likelihood G (bias β a) J := by
  simp only [Weight.total, spins_mass, likelihood, mul_sum]

/-- Every physical likelihood is positive, including for negative finite couplings. -/
theorem bias_likelihood_pos (β : ℝ) (a : E → ℝ) (J : E → Bool) :
    0 < likelihood G (bias β a) J := by
  rw [← mul_pos_iff_of_pos_left (prefactor_pos β a), ← spins_total]
  exact Weight.total_pos _

private theorem spins_expect (β : ℝ) (a v : E → ℝ) (c : ℝ) (f : (E → Bool) → ℝ)
    (h : ∀ y : E → Bool, (∏ e, coin (bias β a e) (y e)) * f y = c * ∏ e, coin (v e) (y e))
    (J : E → Bool) :
    (spins G β a J).expect (fun σ ↦ f (satisfaction G J σ)) =
      c * likelihood G v J / likelihood G (bias β a) J := by
  simp only [Weight.expect, smul_eq_mul, spins_total, spins_mass, mul_assoc, h]
  rw [← div_eq_inv_mul, ← mul_sum, ← mul_sum, mul_div_mul_left _ _ (prefactor_pos β a).ne']
  rfl

variable [DecidableEq E]

/-- A test changing the product density by a factor `c` gives a mixed moment of likelihoods
for any real partition tilt. -/
theorem tilted_eq (β : ℝ) (a v : E → ℝ) (n c : ℝ) (f : (E → Bool) → ℝ)
    (h : ∀ y : E → Bool, (∏ e, coin (bias β a e) (y e)) * f y = c * ∏ e, coin (v e) (y e)) :
    tilted G β a n f =
      c * (∑ J, likelihood G v J * likelihood G (bias β a) J ^ (n - 1)) /
        (∑ J, likelihood G (bias β a) J ^ n) := by
  have hz (J : E → Bool) : (spins G β a J).total ^ n =
      prefactor β a ^ n * likelihood G (bias β a) J ^ n := by
    rw [spins_total, mul_rpow (prefactor_pos β a).le (bias_likelihood_pos G β a J).le]
  have hnum (J : E → Bool) : (spins G β a J).total ^ n *
      (spins G β a J).expect (fun σ ↦ f (satisfaction G J σ)) =
      prefactor β a ^ n * (c * (likelihood G v J * likelihood G (bias β a) J ^ (n - 1))) := by
    rw [hz, spins_expect G β a v c f h, rpow_sub_one (bias_likelihood_pos G β a J).ne']
    simp only [div_eq_mul_inv]
    ac_rfl
  simp only [tilted, hnum]
  simp only [hz, ← mul_sum]
  exact mul_div_mul_left _ _ (rpow_pos_of_pos (prefactor_pos β a) n).ne'

end StatMech.Tilt
