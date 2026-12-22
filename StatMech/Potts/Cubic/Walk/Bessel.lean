module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Central

/-!
# Scalar bounds for the return probability

The partial sums of `∑ (x / 2) ^ (2 * m) / (m !) ^ 2` are at most `exp x / (2 * √x)`, and
`n ! ≤ e * √n * (n / e) ^ n`.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Cubic.Walk

theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := m.succ_mul_centralBinom_succ
    have hp : 0 < (m + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (m.centralBinom ^ 2 * (2 * m + 1)) := by
        rw [h]; ring
      _ ≤ 4 * (4 * (m + 1) ^ 2) * 16 ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) ih
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- Partial sums of the series for the modified Bessel function of order zero. -/
def bessel (L : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ range L, (x / 2) ^ (2 * m) * ((m.factorial : ℝ) ^ 2)⁻¹

theorem bessel_nonneg (L : ℕ) (x : ℝ) : 0 ≤ bessel L x :=
  sum_nonneg fun m _ ↦ mul_nonneg ((even_two_mul m).pow_nonneg _) (by positivity)

private theorem term_sq_le (m : ℕ) (x : ℝ) :
    ((x / 2) ^ (2 * m) * ((m.factorial : ℝ) ^ 2)⁻¹) ^ 2 ≤
      x ^ (2 * m) / (2 * m).factorial * (x ^ (2 * m) / (2 * m + 1).factorial) := by
  have hc : (m.centralBinom : ℝ) * (m.factorial : ℝ) ^ 2 = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [← this]; push_cast; ring
  have hb : (m.centralBinom : ℝ) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
    exact_mod_cast centralBinom_sq_mul_le m
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hB : (0 : ℝ) < m.centralBinom := by exact_mod_cast m.centralBinom_pos
  rw [Nat.factorial_succ]
  push_cast
  rw [← hc]
  have hx : (x / 2) ^ (2 * m) = x ^ (2 * m) / 4 ^ m := by
    rw [div_pow, pow_mul 2]; norm_num
  rw [hx]
  have h16 : (16 : ℝ) ^ m = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16] at hb
  set X := x ^ (2 * m)
  set f := (m.factorial : ℝ)
  set B := (m.centralBinom : ℝ)
  have e1 : (X / 4 ^ m * (f ^ 2)⁻¹) ^ 2 = X ^ 2 / f ^ 4 * (1 / (4 ^ m) ^ 2) := by
    field_simp
  have e2 : X / (B * f ^ 2) * (X / ((2 * m + 1) * (B * f ^ 2))) =
      X ^ 2 / f ^ 4 * (1 / (B ^ 2 * (2 * m + 1))) := by
    field_simp
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hb

theorem bessel_sq_mul_le (L : ℕ) {x : ℝ} (hx : 0 < x) :
    bessel L x ^ 2 * x ≤ Real.exp (2 * x) / 4 := by
  have h1 : bessel L x ^ 2 ≤ (∑ m ∈ range L, x ^ (2 * m) / (2 * m).factorial) *
      ∑ m ∈ range L, x ^ (2 * m) / (2 * m + 1).factorial :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
      fun m _ ↦ term_sq_le m x
  have h2 : ∑ m ∈ range L, x ^ (2 * m) / (2 * m).factorial ≤ Real.cosh x := by
    exact sum_le_hasSum _ (fun _ _ ↦ by positivity) (Real.hasSum_cosh x)
  have h3 : (∑ m ∈ range L, x ^ (2 * m) / (2 * m + 1).factorial) * x ≤ Real.sinh x := by
    rw [sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun m _ ↦ ?_))
      (sum_le_hasSum (range L) (fun _ _ ↦ by positivity) (Real.hasSum_sinh x))
    rw [pow_succ]; ring
  have h0 : 0 ≤ ∑ m ∈ range L, x ^ (2 * m) / ((2 * m + 1).factorial : ℝ) :=
    sum_nonneg fun _ _ ↦ by positivity
  calc bessel L x ^ 2 * x ≤ Real.cosh x * Real.sinh x := by
        refine (mul_le_mul_of_nonneg_right h1 hx.le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul h2 h3 (mul_nonneg h0 hx.le) (Real.cosh_pos x).le
    _ ≤ Real.exp (2 * x) / 4 := by
        have h4 : Real.cosh x * Real.sinh x = Real.sinh (2 * x) / 2 := by
          rw [Real.sinh_two_mul]; ring
        rw [h4, Real.sinh_eq]
        linarith [Real.exp_pos (-(2 * x))]

theorem bessel_le (L : ℕ) {x : ℝ} (hx : 0 < x) :
    bessel L x ≤ Real.exp x * √((4 * x)⁻¹) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h := bessel_sq_mul_le L hx
  rw [mul_inv, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hx]
  push_cast
  linarith

/-- Stirling's upper bound. -/
theorem factorial_le {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  field_simp

end StatMech.Cubic.Walk
