module

public import StatMech.CMR.Cut
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The weighted moment bound for the singleton blue cluster. The exterior weights
and marked observables are arbitrary. No division by an exterior partition sum is needed. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

variable {E Ω : Type*} [Fintype E] [Fintype Ω]

def oddCoeff (t : E → ℝ) : ℝ := ∑ F : Finset E, if Odd F.card then coeff t F else 0

/-- Weighted Cauchy–Schwarz on the odd edge sets, allowing zero weights. -/
theorem oddLinear_sq_le (t ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ)
    (ht : ∀ e, 0 ≤ t e) (he : ∀ e, ε e ^ 2 = 1) :
    oddLinear t ε w X Y ^ 2 ≤ oddCoeff t * oddSum t w X Y := by
  have hc (F : Finset E) : 0 ≤ coeff t F := prod_nonneg fun e _ ↦ ht e
  have hs (F : Finset E) : coeff ε F ^ 2 = 1 := by
    simp only [coeff, ← prod_pow, he, prod_const_one]
  unfold oddLinear oddCoeff oddSum
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ ?_ ?_ ?_
  · intro F _
    split
    · exact hc F
    · exact le_rfl
  · intro F _
    split
    · exact mul_nonneg (hc F) (sq_nonneg _)
    · exact le_rfl
  intro F _
  by_cases h : Odd F.card
  · simp only [ite_eq_left h, mul_pow, hs, one_mul]
    exact le_of_eq (by ring)
  simp [h]

private theorem prefactor_all (k : E → ℝ) :
    prefactor k * ∑ F, coeff (activity k) F = exp (∑ e, k e) := by
  have hp := prod_one_add (f := activity k) univ
  rw [powerset_univ] at hp
  unfold coeff prefactor
  rw [← hp, ← prod_mul_distrib, exp_sum]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [activity, tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_div_cancel₀ _ (cosh_pos _).ne',
    cosh_add_sinh]

/-- Extract the odd part by subtracting the expansion with all couplings negated. -/
theorem prefactor_oddCoeff (k : E → ℝ) :
    prefactor k * oddCoeff (activity k) = sinh (∑ e, k e) := by
  have hm := prefactor_all (fun e ↦ -k e)
  have hp : prefactor (fun e ↦ -k e) = prefactor k := by simp [prefactor]
  rw [hp, sum_neg_distrib] at hm
  rw [sinh_eq, ← hm, ← prefactor_all, ← mul_sub, mul_div_assoc, ← sum_sub_distrib,
    div_eq_mul_inv, sum_mul, oddCoeff]
  refine congrArg (prefactor k * ·) (sum_congr rfl fun F _ ↦ ?_)
  simp only [coeff, activity, tanh_neg, prod_neg]
  by_cases h : Odd F.card
  · rw [ite_eq_left h, h.neg_one_pow]
    ring
  rw [ite_eq_right h, (Nat.not_odd_iff_even.mp h).neg_one_pow, one_mul, sub_self, zero_mul]

private theorem scaled_sinh {h : ℝ} (hh : 0 < h) :
    2 / (exp (2 * h) - 1) * sinh h = exp (-h) := by
  have hd : 0 < exp (2 * h) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hex : exp (-h) * exp (2 * h) = exp h := by
    rw [← exp_add, show -h + 2 * h = h by ring]
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne', sinh_eq, mul_sub, hex]
  ring

/-- Lemma 3 after expanding the ordinary correlation and the two-replica singleton event
in exterior moments. Both expressions use the same one-replica partition sum `Z`. -/
theorem singleton_estimate (k ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) (Z : ℝ)
    (hk : ∀ e, 0 ≤ k e) (he : ∀ e, ε e ^ 2 = 1) (hh : 0 < ∑ e, k e) :
    2 / (exp (2 * ∑ e, k e) - 1) * ((2 * prefactor k * oddLinear (activity k) ε w X Y) / Z) ^ 2 ≤
      (4 * scale k * oddSum (activity k) w X Y) / Z ^ 2 := by
  have ht (e : E) : 0 ≤ activity k e := by
    rw [activity, tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self (hk e))))
      (add_pos (exp_pos _) (exp_pos _)).le
  have hd : 0 < exp (2 * ∑ e, k e) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hc : 2 / (exp (2 * ∑ e, k e) - 1) * (2 * prefactor k) ^ 2 *
      oddCoeff (activity k) = 4 * scale k := by
    rw [scale, ← scaled_sinh hh, ← prefactor_oddCoeff]
    ring
  rw [div_pow, mul_pow, ← mul_div_assoc, ← mul_assoc, ← hc, mul_assoc _ (oddCoeff _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (oddLinear_sq_le _ ε w X Y ht he) (mul_nonneg (div_nonneg (by norm_num) hd.le) (sq_nonneg _)))
    (sq_nonneg Z)

/-- With zero total coupling every odd subset contains a zero factor. -/
theorem singleton_zero (k ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ)
    (hk : ∀ e, 0 ≤ k e) (hh : ∑ e, k e = 0) :
    oddLinear (activity k) ε w X Y = 0 ∧ oddSum (activity k) w X Y = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (fun e _ ↦ hk e)).mp hh
  have hc (F : Finset E) (h : Odd F.card) : coeff (activity k) F = 0 := by
    obtain ⟨e, he⟩ := card_pos.mp h.pos
    exact prod_eq_zero he (by rw [activity, hz e (mem_univ _), tanh_zero])
  constructor
  · refine sum_eq_zero fun F _ ↦ ?_
    split
    · rw [hc F (by assumption), mul_zero, zero_mul]
    · rfl
  refine sum_eq_zero fun F _ ↦ ?_
  split
  · rw [hc F (by assumption), zero_mul]
  · rfl

end StatMech.CMR
