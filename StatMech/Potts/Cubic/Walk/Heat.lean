module

public import StatMech.Potts.Cubic.Walk.Count
public import StatMech.Potts.Cubic.Walk.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The heat bound for closed words

Closed words are counted by multinomial coefficients. Weighting each step makes the count at most
a product over the directions of a Bessel series, evaluated at the mean number of steps per
direction.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic
namespace Walk

theorem closedWords_mul_le (d l : ℕ) (x : ℝ) :
    (closedWords d (2 * l) : ℝ) * (x / 2) ^ (2 * l) ≤
      (2 * l).factorial * bessel (l + 1) x ^ d := by
  have h0 : (0 : ℝ) ≤ (x / 2) ^ (2 * l) := (even_two_mul l).pow_nonneg _
  have h1 : (closedWords d (2 * l) : ℝ) ≤
      ∑ m ∈ piAntidiag (univ : Finset (Fin d)) l, (Nat.multinomial univ (double m) : ℝ) := by
    exact_mod_cast closedWords_le_sum d l
  refine (mul_le_mul_of_nonneg_right h1 h0).trans ?_
  have h2 : bessel (l + 1) x ^ d = ∑ m ∈ Fintype.piFinset fun _ : Fin d ↦ range (l + 1),
      ∏ k, ((x / 2) ^ (2 * m k) * (((m k).factorial : ℝ) ^ 2)⁻¹) := by
    rw [sum_prod_piFinset (range (l + 1))
      fun _ i ↦ (x / 2) ^ (2 * i) * ((i.factorial : ℝ) ^ 2)⁻¹]
    simp [bessel]
  rw [h2, sum_mul, mul_sum]
  have hsub : piAntidiag (univ : Finset (Fin d)) l ⊆
      Fintype.piFinset fun _ : Fin d ↦ range (l + 1) := by
    intro m hm
    have hs := (mem_piAntidiag.mp hm).1
    refine Fintype.mem_piFinset.mpr fun k ↦ mem_range.mpr ?_
    have h : m k ≤ univ.sum m := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
    omega
  refine le_trans (le_of_eq (sum_congr rfl fun m hm ↦ ?_))
    (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ?_)
  · have hs := (mem_piAntidiag.mp hm).1
    rw [multinomial_double, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, hs]
    ring
  · refine mul_nonneg (by positivity) (prod_nonneg fun k _ ↦ ?_)
    exact mul_nonneg ((even_two_mul (m k)).pow_nonneg _) (by positivity)

/-- In one direction the closed words are counted by the central binomial coefficient. -/
theorem closedWords_one_le (l : ℕ) : closedWords 1 (2 * l) ≤ l.centralBinom := by
  have hsub : piAntidiag (univ : Finset (Fin 1)) l ⊆ {fun _ ↦ l} := by
    intro m hm
    have hs := (mem_piAntidiag.mp hm).1
    rw [mem_singleton]
    ext k
    rw [Subsingleton.elim k 0]
    simpa using hs
  refine (closedWords_le_sum 1 l).trans ((sum_le_sum_of_subset hsub).trans (le_of_eq ?_))
  rw [sum_singleton]
  have h := multinomial_double fun _ : Fin 1 ↦ l
  have h2 := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
  rw [show 2 * l - l = l by omega, ← Nat.centralBinom_eq_two_mul_choose] at h2
  have hf : (l.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((Nat.multinomial univ (double fun _ : Fin 1 ↦ l) : ℕ) : ℝ) = l.centralBinom := by
    rw [h]
    simp only [univ_unique, sum_const, prod_const, card_singleton, one_smul, pow_one]
    rw [← h2]
    push_cast
    field_simp
  exact_mod_cast h3

end Walk

open Walk

/-- The return probability is at most a Gaussian heat kernel, up to a factor of order `√l`. -/
theorem ret_le_heat {d l : ℕ} (hd : 0 < d) (hl : 0 < l) :
    ret d l ≤ Real.exp 1 * √(2 * l) * ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set x : ℝ := 2 * l / d with hx
  have hx0 : 0 < x := by positivity
  set Z : ℝ := ((d : ℝ) / (8 * l)) ^ ((d : ℝ) / 2)
  have hZ : √((4 * x)⁻¹) ^ d = Z := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    · rw [hx]; field_simp; norm_num
    · ring
  have hB : bessel (l + 1) x ^ d ≤ Real.exp 1 ^ (2 * l) * Z := by
    refine (pow_le_pow_left₀ (bessel_nonneg _ _) (bessel_le _ hx0) d).trans (le_of_eq ?_)
    rw [mul_pow, hZ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2
    rw [hx]; push_cast; field_simp
  have hF := factorial_le (show 0 < 2 * l by omega)
  push_cast at hF
  have hP : (0 : ℝ) < (x / 2) ^ (2 * l) := by positivity
  have hQ : (0 : ℝ) < (2 * d : ℝ) ^ (2 * l) := by positivity
  have hE : (0 : ℝ) < Real.exp 1 ^ (2 * l) := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  rw [ret, div_le_iff₀ hQ]
  refine le_of_mul_le_mul_right ?_ hP
  calc (closedWords d (2 * l) : ℝ) * (x / 2) ^ (2 * l)
      ≤ (2 * l).factorial * bessel (l + 1) x ^ d := closedWords_mul_le d l x
    _ ≤ (Real.exp 1 * √(2 * l) * (2 * l / Real.exp 1) ^ (2 * l)) *
          (Real.exp 1 ^ (2 * l) * Z) :=
        mul_le_mul hF hB (pow_nonneg (bessel_nonneg _ _) _) (by positivity)
    _ = Real.exp 1 * √(2 * l) * Z * (2 * l : ℝ) ^ (2 * l) := by
        rw [div_pow]; field_simp
    _ = Real.exp 1 * √(2 * l) * Z * (2 * d : ℝ) ^ (2 * l) * (x / 2) ^ (2 * l) := by
        rw [mul_assoc _ ((2 * d : ℝ) ^ (2 * l)), ← mul_pow]
        congr 2
        rw [hx]; field_simp

/-- In one direction the return probability is at most `1 / √(2 * l + 1)`. -/
theorem Walk.ret_one_sq_le (l : ℕ) : ret 1 l ^ 2 ≤ 1 / (2 * l + 1) := by
  have h1 : (closedWords 1 (2 * l) : ℝ) ≤ l.centralBinom := by exact_mod_cast closedWords_one_le l
  have h2 : (l.centralBinom : ℝ) ^ 2 * (2 * l + 1) ≤ 16 ^ l := by
    exact_mod_cast centralBinom_sq_mul_le l
  have h3 : ((2 * (1 : ℕ) : ℝ) ^ (2 * l)) ^ 2 = 16 ^ l := by
    rw [← pow_mul, mul_comm 2 l, mul_assoc, mul_comm l, pow_mul]; norm_num
  rw [ret, div_pow, h3, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2
  exact pow_le_pow_left₀ (by positivity) h1 2

end StatMech.Cubic
