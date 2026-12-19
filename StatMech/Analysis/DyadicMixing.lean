module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing dyadic mixing estimates

The two scale regimes in the four-arm covariance estimate share one separable
majorant. Taking the square root of the decay ratio absorbs the entire region
of overlapping annuli, including at zero decay ratio.
-/
public section
open Finset
namespace StatMech

/-- Explicit bound independent of the number of scales. -/
theorem dyadic_mixing_bound (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (m : ℕ) (f : Fin (m + 1) → Fin (m + 1) → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (far : ∀ i j, i.val + 3 ≤ j.val → f i j ≤ q * ρ ^ (i.val + (m - j.val)))
    (near : ∀ i j, j.val < i.val + 3 → f i j ≤ q * ρ ^ m) :
    (∑ i, ∑ j, f i j) ≤ (1 / (1 - Real.sqrt ρ)) ^ 2 * q := by
  let r := Real.sqrt ρ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r < 1 := lt_of_not_ge fun h ↦ h₁.not_ge (Real.one_le_sqrt.mp h)
  have decay (k l : ℕ) (hl : l ≤ 2 * k) : ρ ^ k ≤ r ^ l := by
    calc
      ρ ^ k = (r ^ 2) ^ k := by rw [show r ^ 2 = ρ from Real.sq_sqrt h₀]
      _ ≤ r ^ l := by rw [← pow_mul]; exact pow_le_pow_of_le_one hr hr₁.le hl
  have geo : (∑ i : Fin (m + 1), r ^ i.val) ≤ 1 / (1 - r) := by
    rw [Fin.sum_univ_eq_sum_range fun i ↦ r ^ i]
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1) hr hr₁
  have rev : (∑ j : Fin (m + 1), r ^ (m - j.val)) = ∑ i : Fin (m + 1), r ^ i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ r ^ (m - j)),
      Fin.sum_univ_eq_sum_range (fun i ↦ r ^ i)]
    exact sum_range_reflect (fun i ↦ r ^ i) (m + 1)
  calc
    _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), q * (r ^ i.val * r ^ (m - j.val)) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rw [← pow_add]
      rcases le_or_gt (i.val + 3) j.val with h | h
      · exact (far i j h).trans (mul_le_mul_of_nonneg_left (decay _ _ (by omega)) hq)
      · exact (near i j h).trans (mul_le_mul_of_nonneg_left (decay _ _ (by omega)) hq)
    _ = (∑ i : Fin (m + 1), r ^ i.val) ^ 2 * q := by
      simp_rw [← mul_sum]
      rw [← sum_mul, rev, sq, mul_comm q]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ pow_nonneg hr _) geo 2) hq

theorem dyadic_mixing (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Fin (m + 1) → Fin (m + 1) → ℝ) (q : ℝ), 0 ≤ q →
      (∀ i j, i.val + 3 ≤ j.val → f i j ≤ q * ρ ^ (i.val + (m - j.val))) →
      (∀ i j, j.val < i.val + 3 → f i j ≤ q * ρ ^ m) →
      (∑ i, ∑ j, f i j) ≤ C * q := by
  have hr : Real.sqrt ρ < 1 := lt_of_not_ge fun h ↦ h₁.not_ge (Real.one_le_sqrt.mp h)
  exact ⟨_, pow_pos (one_div_pos.mpr (sub_pos.mpr hr)) 2, dyadic_mixing_bound ρ h₀ h₁⟩

end StatMech
