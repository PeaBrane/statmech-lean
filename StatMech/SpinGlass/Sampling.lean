module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith

/-!
# Sampling a block face without replacement

Fix the values of the movable children. A uniform permutation assigns them to the free
positions, of which a prescribed set lies on the face. Pinned children are excluded from
both the population and the sample in this calculation.
-/
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace StatMech.SpinGlass

variable {I : Type*} [Fintype I]

private theorem perm_mean (x : I → ℝ) (π : Equiv.Perm I) :
    (𝔼 i, x (π i)) = 𝔼 i, x i :=
  Fintype.expect_equiv π _ _ fun _ ↦ rfl

variable [DecidableEq I] [Nonempty I]

/-- A specified free position sees the mean of all movable labels. -/
theorem perm_position_mean (x : I → ℝ) (i : I) :
    (𝔼 π : Equiv.Perm I, x (π i)) = 𝔼 k, x k := by
  have he (j : I) : (𝔼 π : Equiv.Perm I, x (π i)) = 𝔼 π : Equiv.Perm I, x (π j) := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π ↦ ?_
    change x (π i) = x (π (Equiv.swap i j j))
    rw [Equiv.swap_apply_right]
  calc
    _ = 𝔼 j : I, 𝔼 π : Equiv.Perm I, x (π j) := by
      simp_rw [← he, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      simp_rw [perm_mean, Fintype.expect_const]

omit [Nonempty I] in
/-- Centered values at two distinct positions of a uniform permutation have nonpositive
covariance. Fixing the first position makes the other positions exchangeable. -/
theorem perm_pair_nonpos (y : I → ℝ) (hy : (𝔼 i, y i) = 0) {i j : I} (hij : i ≠ j) :
    (𝔼 π : Equiv.Perm I, y (π i) * y (π j)) ≤ 0 := by
  let c (k : I) := 𝔼 π : Equiv.Perm I, y (π i) * y (π k)
  have hc (k : I) (hk : i ≠ k) : c j = c k := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ fun π ↦ ?_
    change _ = y (π (Equiv.swap j k i)) * y (π (Equiv.swap j k k))
    rw [Equiv.swap_apply_of_ne_of_ne hij hk, Equiv.swap_apply_right]
  have hz : (𝔼 k, c k) = 0 := by
    unfold c
    rw [expect_comm]
    simp_rw [← mul_expect, perm_mean, hy, mul_zero, expect_const_zero]
  by_contra! h
  have hpos : 0 < 𝔼 k, c k := by
    refine expect_pos' (fun k _ ↦ ?_) ⟨j, mem_univ _, h⟩
    by_cases hk : i = k
    · subst k
      exact expect_nonneg fun π _ ↦ mul_self_nonneg _
    · rw [← hc k hk]
      exact h.le
  exact hpos.ne' hz

/-- The mean squared sampling error on any nonempty face is at most the reciprocal of its
size. The observed values need only lie in the interval from −1 to 1. -/
theorem perm_sample_sq_le (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (s : Finset I) (hs : s.Nonempty) :
    (𝔼 π : Equiv.Perm I, ((𝔼 i ∈ s, x (π i)) - 𝔼 j, x j) ^ 2) ≤ 1 / (s.card : ℝ) := by
  let m := 𝔼 i, x i
  let y := fun i ↦ x i - m
  have hy : (𝔼 i, y i) = 0 := by
    rw [show y = fun i ↦ x i - m from rfl, expect_sub_distrib, Fintype.expect_const]
    exact sub_self m
  have hd : (𝔼 i, y i ^ 2) ≤ 1 := by
    calc
      _ ≤ 𝔼 i, (1 - 2 * m * y i) := by
        refine expect_le_expect fun i _ ↦ ?_
        have hi : x i ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hx i)
        unfold y
        nlinarith [sq_nonneg m]
      _ = 1 := by
        rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect, hy, mul_zero, sub_zero]
  have hp (i j : I) :
      (𝔼 π : Equiv.Perm I, y (π i) * y (π j)) ≤ if i = j then 1 else 0 := by
    split
    next h =>
      subst j
      simp_rw [← sq]
      exact (perm_position_mean (fun k ↦ y k ^ 2) i).trans_le hd
    next h => exact perm_pair_nonpos y hy h
  have hsum : (𝔼 π : Equiv.Perm I, (∑ i ∈ s, y (π i)) ^ 2) ≤ s.card := by
    simp_rw [sq, sum_mul, mul_sum, expect_sum_comm]
    refine (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hp i j).trans_eq ?_
    simp
  have he (π : Equiv.Perm I) :
      (𝔼 i ∈ s, x (π i)) - 𝔼 j, x j = (∑ i ∈ s, y (π i)) / (s.card : ℝ) := by
    rw [← expect_eq_sum_div_card]
    unfold y
    rw [expect_sub_distrib, expect_const hs]
  simp_rw [he, div_pow, ← expect_div]
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn, one_mul, sq]
  exact mul_le_mul_of_nonneg_right hsum hn.le

/-- The expected absolute error is at most one over the square root of the sample size. -/
theorem perm_sample_abs_le (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (s : Finset I) (hs : s.Nonempty) :
    (𝔼 π : Equiv.Perm I, |(𝔼 i ∈ s, x (π i)) - 𝔼 j, x j|) ≤ Real.sqrt (1 / (s.card : ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  let d (π : Equiv.Perm I) := (𝔼 i ∈ s, x (π i)) - 𝔼 j, x j
  have h := expect_mul_sq_le_sq_mul_sq univ (fun π ↦ |d π|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at h
  exact h.trans (perm_sample_sq_le x hx s hs)

end StatMech.SpinGlass
