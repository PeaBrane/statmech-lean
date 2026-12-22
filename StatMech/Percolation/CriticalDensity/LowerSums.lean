module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Elementary estimates for the lower bound

Tails of inverse squares, the double sum over the pairs that jump over a block, and two inequalities
for exponentials.
-/
@[expose] public section
open Finset
namespace StatMech.Excess.Lower

/-- `∑_{l < L} 1 / (m + 1 + l)² ≤ 1 / m`. -/
theorem sum_inv_sq_le {m : ℝ} (hm : 0 < m) (L : ℕ) :
    ∑ l ∈ range L, 1 / (m + 1 + l) ^ 2 ≤ 1 / m := by
  suffices h : ∑ l ∈ range L, 1 / (m + 1 + l) ^ 2 ≤ 1 / m - 1 / (m + L) from
    h.trans (sub_le_self _ (by positivity))
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have h : 1 / (m + 1 + L) ^ 2 ≤ 1 / (m + L) - 1 / (m + (L + 1 : ℕ)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(by positivity : 0 < m + L)]
    linarith

/-- `∑_{j < L} 1 / (m + j) ≤ log ((m + L - 1) / (m - 1))`. -/
theorem sum_inv_le_log {m : ℝ} (hm : 1 < m) (L : ℕ) :
    ∑ j ∈ range L, 1 / (m + j) ≤ Real.log ((m + L - 1) / (m - 1)) := by
  have hm' : 0 < m - 1 := sub_pos.mpr hm
  induction L with
  | zero => simp [div_self hm'.ne']
  | succ L ih =>
    have h₁ : 0 < m + L - 1 := by have : (0 : ℝ) ≤ L := L.cast_nonneg; linarith
    have h₂ : 0 < m + L := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    have h₃ : (m + L - 1) / (m + L) - 1 = -(1 / (m + L)) := by field_simp; ring
    rw [Real.log_div h₁.ne' h₂.ne', h₃] at h
    rw [Real.log_div h₁.ne' hm'.ne'] at ih
    rw [sum_range_succ, Real.log_div (by push_cast; linarith) hm'.ne']
    have h₄ : m + (L + 1 : ℕ) - 1 = m + L := by push_cast; ring
    rw [h₄]
    linarith

/-- The sum of the inverse squares of the lengths of the pairs that jump over a block of `6 n`
points, with both endpoints at distance less than `C n` from the block, is at most `log C`. -/
theorem sum_jump_le {n C : ℕ} (hn : 1 ≤ n) (hC : 2 ≤ C) :
    ∑ j ∈ range (C * n), ∑ l ∈ range (C * n), 1 / (6 * n + 1 + j + l : ℝ) ^ 2 ≤
      Real.log C := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  calc _ ≤ ∑ j ∈ range (C * n), 1 / (6 * n + j : ℝ) := sum_le_sum fun j _ ↦ by
        have h := sum_inv_sq_le (m := 6 * n + j) (by positivity) (C * n)
        refine le_trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_)) h
        ring
    _ ≤ _ := sum_inv_le_log (m := 6 * n) (by linarith) (C * n)
    _ ≤ _ := by
        refine Real.log_le_log (div_pos (by push_cast; nlinarith) (by linarith)) ?_
        rw [div_le_iff₀ (by linarith)]
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hC') (sub_nonneg.mpr hn')]

/-- For small `q` the number `1 - q` is at least `exp (-(1 + ε) q)`. -/
theorem exp_le_one_sub {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (h : (1 + ε) * q ≤ ε) :
    Real.exp (-((1 + ε) * q)) ≤ 1 - q := by
  have h₀ : 0 < 1 + (1 + ε) * q := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h₀ (by linarith [Real.add_one_le_exp ((1 + ε) * q)])).trans ?_
  rw [inv_le_iff_one_le_mul₀ h₀]
  nlinarith

/-- `(1 - t)^k ≤ 1 - t k / 2` when `t k ≤ 1`. -/
theorem one_sub_pow_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) {k : ℕ} (hk : t * k ≤ 1) :
    (1 - t) ^ k ≤ 1 - t * k / 2 := by
  have h₀ : 0 < 1 + t * k := by positivity
  have h₁ : (1 - t) ^ k ≤ Real.exp (-(t * k)) := by
    calc (1 - t) ^ k ≤ Real.exp (-t) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.mpr ht₁) (by linarith [Real.add_one_le_exp (-t)]) k
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  refine h₁.trans ?_
  rw [Real.exp_neg]
  refine (inv_anti₀ h₀ (by linarith [Real.add_one_le_exp (t * k)])).trans ?_
  rw [inv_le_iff_one_le_mul₀ h₀]
  nlinarith [mul_nonneg ht k.cast_nonneg]

end StatMech.Excess.Lower
