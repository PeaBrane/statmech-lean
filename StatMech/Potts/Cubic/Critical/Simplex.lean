module

public import StatMech.Finite.Probability
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Two bounds for the tilted average of a color distribution

For fractions `y` with sum one, the average of `y` under weights proportional to `exp (J * y)`
is at most `1 / q + J / 2 * ∑ (y - 1 / q) ^ 2`, and at most a soft maximum of `y`.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Cubic.Critical

theorem exp_sub_le {a b : ℝ} (h : b ≤ a) :
    Real.exp a - Real.exp b ≤ (a - b) * (Real.exp a + Real.exp b) / 2 := by
  have h1 := Real.le_log_one_add_of_nonneg (x := Real.exp (a - b) - 1)
    (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr h)))
  rw [add_sub_cancel, Real.log_exp, div_le_iff₀ (by linarith [Real.exp_pos (a - b)])] at h1
  have h2 : Real.exp a = Real.exp (a - b) * Real.exp b := by rw [← Real.exp_add, sub_add_cancel]
  rw [h2]
  nlinarith [Real.exp_pos b]

theorem mul_exp_sub_le (a b : ℝ) :
    (a - b) * (Real.exp a - Real.exp b) ≤ (a - b) ^ 2 * (Real.exp a + Real.exp b) / 2 := by
  rcases le_total b a with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (exp_sub_le h) (sub_nonneg.mpr h)]
  · nlinarith [mul_le_mul_of_nonneg_left (exp_sub_le h) (sub_nonneg.mpr h)]

variable {q : ℕ}

theorem sq_le_of_sum_eq_zero (w : Fin q → ℝ) (h : ∑ c, w c = 0) (c : Fin q) :
    q * w c ^ 2 ≤ (q - 1) * ∑ b, w b ^ 2 := by
  have h1 : ∑ b ∈ univ.erase c, w b = -w c := by
    rw [← add_sum_erase univ w (mem_univ c)] at h
    linarith
  have h2 := sq_sum_le_card_mul_sum_sq (s := univ.erase c) (f := w)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact c.elim0
  rw [h1, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, Nat.cast_sub hq,
    Nat.cast_one] at h2
  rw [← add_sum_erase univ (fun b ↦ w b ^ 2) (mem_univ c)]
  linarith

/-- The gradient of the logarithmic partition function is one half Lipschitz at the origin. -/
theorem sum_exp_mul_le (w : Fin q → ℝ) (h : ∑ c, w c = 0) :
    ∑ c, Real.exp (w c) * w c ≤ (∑ c, Real.exp (w c)) * ((∑ c, w c ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set S := ∑ c, w c ^ 2 with hS
  have hone : ∑ _c : Fin q, (1 : ℝ) = q := by simp
  have h1 : ∑ c, ∑ b, (w c - w b) * (Real.exp (w c) - Real.exp (w b)) =
      2 * q * ∑ c, Real.exp (w c) * w c := by
    have : ∀ c b, (w c - w b) * (Real.exp (w c) - Real.exp (w b)) =
        Real.exp (w c) * w c * 1 - w c * Real.exp (w b) - Real.exp (w c) * w b +
          1 * (Real.exp (w b) * w b) := fun c b ↦ by ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h, hone]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∑ c, ∑ b, (w c - w b) ^ 2 * (Real.exp (w c) + Real.exp (w b)) / 2 =
      ∑ c, Real.exp (w c) * (q * w c ^ 2 + S) := by
    have : ∀ c b, (w c - w b) ^ 2 * (Real.exp (w c) + Real.exp (w b)) / 2 =
        2⁻¹ * (Real.exp (w c) * w c ^ 2 * 1 + Real.exp (w c) * w b ^ 2 +
          (w c ^ 2 * Real.exp (w b) + 1 * (Real.exp (w b) * w b ^ 2))) -
        (Real.exp (w c) * w c * w b + w c * (Real.exp (w b) * w b)) := fun c b ↦ by ring
    have h0 : ∀ c, Real.exp (w c) * (q * w c ^ 2 + S) =
        Real.exp (w c) * w c ^ 2 * q + Real.exp (w c) * S := fun c ↦ by ring
    simp_rw [this, h0, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, h,
      hone, ← hS]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : 2 * q * ∑ c, Real.exp (w c) * w c ≤ ∑ c, Real.exp (w c) * (q * w c ^ 2 + S) := by
    rw [← h1, ← h2]
    exact sum_le_sum fun c _ ↦ sum_le_sum fun b _ ↦ mul_exp_sub_le _ _
  have h4 : ∑ c, Real.exp (w c) * (q * w c ^ 2 + S) ≤ ∑ c, Real.exp (w c) * (q * S) := by
    refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [sq_le_of_sum_eq_zero w h c]
  rw [← sum_mul] at h4
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * q)
  linarith

/-- Mean match under the tilted weights, in terms of the squared distance to uniform. -/
theorem tilted_le_sq (hq : 0 < q) (y : Fin q → ℝ) (hy : ∑ c, y c = 1) {J : ℝ} (hJ : 0 < J) :
    ∑ c, Real.exp (J * y c) * y c ≤
      (∑ c, Real.exp (J * y c)) * (1 / q + J / 2 * ∑ c, (y c - 1 / q) ^ 2) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h0 : ∑ c, J * (y c - 1 / q) = 0 := by
    rw [← mul_sum, sum_sub_distrib, hy]
    simp [hq']
  have h := sum_exp_mul_le (fun c ↦ J * (y c - 1 / q)) h0
  have he (c : Fin q) :
      Real.exp (J * (y c - 1 / q)) = Real.exp (-(J / q)) * Real.exp (J * y c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he, mul_pow, ← mul_sum, mul_assoc] at h
  have h := le_of_mul_le_mul_left h (Real.exp_pos _)
  have h5 : ∑ c, Real.exp (J * y c) * (J * (y c - 1 / q)) =
      J * (∑ c, Real.exp (J * y c) * y c - (∑ c, Real.exp (J * y c)) * (1 / q)) := by
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [h5] at h
  refine le_of_mul_le_mul_left ?_ hJ
  linarith

/-- Mean match under the tilted weights, through a tangent of the log-sum-exp function. -/
theorem tilted_le_soft (y : Fin q → ℝ) (J : ℝ) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    ∑ c, Real.exp (J * y c) * y c ≤ (∑ c, Real.exp (J * y c)) *
      (t⁻¹ * ((∑ c, Real.exp (t * y c)) / z - 1 + Real.log z)) := by
  rw [sum_mul]
  refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  have h1 : Real.exp (t * y c) ≤ ∑ b, Real.exp (t * y b) :=
    single_le_sum (f := fun b ↦ Real.exp (t * y b)) (fun b _ ↦ (Real.exp_pos _).le) (mem_univ c)
  have h2 := Real.add_one_le_exp (t * y c - Real.log z)
  rw [Real.exp_sub, Real.exp_log hz] at h2
  have h3 := div_le_div_of_nonneg_right h1 hz.le
  linarith

end StatMech.Cubic.Critical
