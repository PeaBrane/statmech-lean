module

public import StatMech.Potts.Cubic.Walk.Pairing
public import StatMech.Potts.Cubic.Walk.Heat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Return probabilities of simple random walk

The kernel on the periodic cube is compared with return probabilities on the integer lattice.
These are bounded by pairings for few steps and by a heat kernel for many steps. Together the
bounds give the sum of all return probabilities in dimension at least 100, up to two per cent.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

open Walk

private theorem tendsto_of_sq_le {a : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ l in atTop, a l ^ 2 ≤ C * (1 / ((l : ℝ) + 1))) (h0 : ∀ l, 0 ≤ a l) :
    Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℕ ↦ √(C * (1 / ((l : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simpa using this.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall h0) (h.mono fun l hl ↦ Real.le_sqrt_of_sq_le hl)

private theorem heat_factor_le {d l : ℕ} (hd : 2 ≤ d) (hl : d ≤ l) :
    ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) ≤ (d : ℝ) / (8 * l) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl' : (d : ℝ) ≤ l := by exact_mod_cast hl
  have hz : (0 : ℝ) < d / (8 * l) := by
    have : (0 : ℝ) < l := by linarith
    positivity
  have hz1 : (d : ℝ) / (8 * l) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  calc ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) / (8 * l)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
    _ = _ := Real.rpow_one _

/-- Return probabilities vanish as the number of steps grows. One direction needs the central
binomial coefficient, because there the heat bound does not decay. -/
theorem ret_tendsto {d : ℕ} (hd : 0 < d) : Tendsto (ret d) atTop (𝓝 0) := by
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · refine tendsto_of_sq_le (C := (d : ℝ) ^ 2) ?_ (ret_nonneg d)
    filter_upwards [eventually_ge_atTop d] with l hl
    have hl0 : 0 < l := by omega
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
    have h := (ret_le_heat hd hl0).trans
      (mul_le_mul_of_nonneg_left (heat_factor_le h2 hl) (by positivity))
    have he : Real.exp 1 ^ 2 ≤ 9 := by
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    refine (pow_le_pow_left₀ (ret_nonneg d l) h 2).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc Real.exp 1 ^ 2 * (2 * l) * ((d : ℝ) / (8 * l)) ^ 2
        ≤ 9 * (2 * l) * ((d : ℝ) / (8 * l)) ^ 2 := by gcongr
      _ = (d : ℝ) ^ 2 * (9 / (32 * l)) := by field_simp; ring
      _ ≤ (d : ℝ) ^ 2 * (1 / (l + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  · obtain rfl : d = 1 := by omega
    refine tendsto_of_sq_le (C := 1) (Eventually.of_forall fun l ↦ ?_) (ret_nonneg 1)
    refine (ret_one_sq_le l).trans ?_
    rw [one_mul]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (0 : ℝ) ≤ l := by positivity
    linarith

/-! ### The sum of the return probabilities -/

private theorem cube_le_two_pow {d : ℕ} (hd : 100 ≤ d) : 4000 * d ^ 3 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    have : (d + 1) ^ 3 ≤ 2 * d ^ 3 := by nlinarith [Nat.mul_le_mul hd hd]
    omega

/-- For more than `d` steps the heat bound is small and summable. -/
private theorem ret_tail_le {d l : ℕ} (hd : 100 ≤ d) (hl : d < l) :
    ret d l ≤ 6 * d ^ 3 / 2 ^ d * ((l : ℝ) ^ 2)⁻¹ := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hl' : (d : ℝ) < l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hz : (0 : ℝ) < d / l := by positivity
  have hz1 : (d : ℝ) / l ≤ 1 := by rw [div_le_one hl0]; exact hl'.le
  have h1 : ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ d * ((d : ℝ) / l) ^ 3 := by
    have e : (d : ℝ) / (8 * l) = 1 / 8 * (d / l) := by field_simp
    rw [e, Real.mul_rpow (by norm_num) hz.le]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · calc (1 / 8 : ℝ) ^ ((d : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
        _ = (1 / 2 : ℝ) ^ d := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast]
            congr 1; ring
    · calc ((d : ℝ) / l) ^ ((d : ℝ) / 2) ≤ ((d : ℝ) / l) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
        _ = ((d : ℝ) / l) ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  have h2 : √(2 * (l : ℝ)) ≤ 2 * l := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  refine (ret_le_heat (by omega) (by omega)).trans ?_
  calc Real.exp 1 * √(2 * l) * ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2)
      ≤ 3 * (2 * l) * ((1 / 2 : ℝ) ^ d * ((d : ℝ) / l) ^ 3) := by
        have := Real.exp_one_lt_three.le
        gcongr
    _ = 6 * d ^ 3 / 2 ^ d * ((l : ℝ) ^ 2)⁻¹ := by
        rw [div_pow, div_pow, one_pow]; field_simp; norm_num

/-- The return probabilities at positive times sum to at most `1.02 / (2 * d)`. The first three
terms and the range up to `d` use pairings, the rest uses the heat bound. -/
theorem sum_ret_le {d : ℕ} (hd : 100 ≤ d) (K : ℕ) :
    ∑ l ∈ Icc 1 K, ret d l ≤ 1.02 / (2 * d) := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (0 : ℝ) < 2 * d := by linarith
  have hsub : Icc 1 K ⊆ Ioc 0 (d + K) := by
    intro l; simp only [mem_Icc, mem_Ioc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ ret_nonneg d l).trans ?_
  rw [← sum_Ioc_consecutive _ (Nat.zero_le d) (Nat.le_add_right d K),
    ← sum_Ioc_consecutive _ (Nat.zero_le 3) (show 3 ≤ d by omega)]
  have h1 := ret_le_pairing d 1
  have h2 := ret_le_pairing d 2
  have h3 := ret_le_pairing d 3
  have h4 := ret_le_pairing d 4
  norm_num [Nat.doubleFactorial] at h1 h2 h3 h4
  have hfirst : ∑ l ∈ Ioc 0 3, ret d l = ret d 1 + ret d 2 + ret d 3 := by
    rw [show Ioc 0 3 = {1, 2, 3} by decide]
    simp [add_assoc]
  have hmid : ∑ l ∈ Ioc 3 d, ret d l ≤ d * ret d 4 := by
    refine (sum_le_card_nsmul _ _ (ret d 4) fun l hl ↦ ?_).trans ?_
    · exact ret_antitone d (by simp only [mem_Ioc] at hl; omega)
    · rw [Nat.card_Ioc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (ret_nonneg d 4)
      exact_mod_cast Nat.sub_le d 3
  have htail : ∑ l ∈ Ioc d (d + K), ret d l ≤ 6 * d ^ 3 / 2 ^ d * (d : ℝ)⁻¹ := by
    refine (sum_le_sum fun l hl ↦ ret_tail_le hd (mem_Ioc.mp hl).1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_Ioc_inv_sq_le_sub (by omega) (Nat.le_add_right d K)).trans ?_
    exact sub_le_self _ (by positivity)
  have hpow : (4000 : ℝ) * d ^ 3 ≤ 2 ^ d := by exact_mod_cast cube_le_two_pow hd
  have htail2 : 6 * (d : ℝ) ^ 3 / 2 ^ d * (d : ℝ)⁻¹ ≤ 0.003 / (2 * d) := by
    have : 6 * (d : ℝ) ^ 3 / 2 ^ d ≤ 0.0015 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc 6 * (d : ℝ) ^ 3 / 2 ^ d * (d : ℝ)⁻¹ ≤ 0.0015 * (d : ℝ)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  have hsum : 1 / (2 * (d : ℝ)) + 3 / (2 * d) ^ 2 + 15 / (2 * d) ^ 3 + d * (105 / (2 * d) ^ 4) ≤
      1.017 / (2 * d) := by
    have e : 1 / (2 * (d : ℝ)) + 3 / (2 * d) ^ 2 + 15 / (2 * d) ^ 3 + d * (105 / (2 * d) ^ 4) =
        (1 + 3 / (2 * d) + 67.5 / (2 * d) ^ 2) / (2 * d) := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hM.le
    have a1 : 3 / (2 * (d : ℝ)) ≤ 0.015 := by
      rw [div_le_iff₀ hM]; linarith
    have a2 : 67.5 / (2 * (d : ℝ)) ^ 2 ≤ 0.0017 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h1' : ret d 1 ≤ 1 / (2 * d) := h1.trans (le_of_eq (by field_simp))
  have hmid2 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ d)
  have hend : (1.017 : ℝ) / (2 * d) + 0.003 / (2 * d) = 1.02 / (2 * d) := by ring
  rw [hfirst]
  linarith

end StatMech.Cubic
