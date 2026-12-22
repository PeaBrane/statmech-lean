module

public import StatMech.Potts.Cubic.Sparse.Limit
public import StatMech.Potts.Cubic.Sparse.Returns
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dimension three

Leaves of two sites, radii `1024 * 16 ^ j` and gaps `896 * 16 ^ j`. The Green function at distance
`r` is of order `r ^ (-1 / 2)` by the return probabilities alone, so the row sums over the
`2 ^ j` leaves at the `j`th gap converge. Radii grow like the fourth power of the number of
leaves, which gives a stretched exponential with exponent `1 / 4`.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse

/-! ### Counting with geometric radii -/

/-- If a leaf has at most `exp σ` shapes and the fork at height `j + 1` at most `exp (p + r * j)`
places, then each leaf costs at most `σ + p + r`. -/
theorem familyCount_le {d S : ℕ} {R : ℕ → ℕ} {σ p r : ℝ} (hS : (S : ℝ) ≤ Real.exp σ)
    (hR : ∀ j, (2 : ℝ) * (2 * R (j + 1) + 1) ^ (d - 1) ≤ Real.exp (p + r * j)) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (k : ℕ) : (familyCount d S R k : ℝ) ≤ Real.exp (2 ^ k * (σ + p + r)) := by
  suffices (familyCount d S R k : ℝ) ≤ Real.exp (2 ^ k * (σ + p + r) - p - r * (k + 1)) by
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ r * (k + 1) := by positivity
    linarith
  induction k with
  | zero =>
    refine hS.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  | succ k ih =>
    simp only [familyCount]
    push_cast
    calc _ ≤ Real.exp (p + r * k) * Real.exp (2 ^ k * (σ + p + r) - p - r * (k + 1)) ^ 2 := by
          gcongr
          exact hR k
      _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring

/-- A lower bound for the logarithm of the number of colors. -/
theorem log_colors {q : ℕ} (hq : 10 ^ 20 ≤ q) : 46 ≤ Real.log q := by
  have hq' : (10 : ℝ) ^ 20 ≤ q := by exact_mod_cast hq
  rw [Real.le_log_iff_exp_le (by linarith [show (0 : ℝ) < 10 ^ 20 by positivity])]
  refine le_trans ?_ hq'
  calc Real.exp 46 = Real.exp 1 ^ 46 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.7183 : ℝ) ^ 46 := by
        gcongr
        linarith [Real.exp_one_lt_d9]
    _ ≤ 10 ^ 20 := by norm_num

/-! ### The layout -/

namespace Three

def radii : ℕ → ℕ
  | 0 => 2
  | j + 1 => 1024 * 16 ^ j

def gaps (j : ℕ) : ℕ := 896 * 16 ^ j

theorem radii_step (j : ℕ) : 2 * radii j + gaps j ≤ radii (j + 1) := by
  rcases j with _ | j
  · simp [radii, gaps]
  · simp only [radii, gaps, pow_succ]
    omega

theorem radii_le (k : ℕ) : radii k ≤ 64 * (2 ^ k) ^ 4 := by
  rcases k with _ | k
  · simp [radii]
  · have : ((2 : ℕ) ^ (k + 1)) ^ 4 = 16 * 16 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, pow_succ]
      norm_num
      ring
    simp only [radii, this]
    omega

theorem count_le (k : ℕ) :
    (familyCount 3 (2 * 3 * (2 * 3 - 1) ^ (2 - 2)) radii k : ℝ) ≤
      Real.exp (11.7 * ((2 : ℕ) * 2 ^ k)) := by
  have h := familyCount_le (d := 3) (S := 2 * 3 * (2 * 3 - 1) ^ (2 - 2)) (R := radii)
    (σ := Real.log 6) (p := Real.log (2 * 2049 ^ 2)) (r := Real.log 256)
    (by rw [Real.exp_log (by norm_num)]; norm_num) (fun j ↦ ?_) (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num)) k
  · refine h.trans (Real.exp_le_exp.mpr ?_)
    have h1 : Real.log 6 + Real.log (2 * 2049 ^ 2) + Real.log 256 ≤ 23.4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
        Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp 23.4 = Real.exp 1 ^ 23 * Real.exp 0.4 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      have h3 : (1.4 : ℝ) ≤ Real.exp 0.4 := by linarith [Real.add_one_le_exp (0.4 : ℝ)]
      rw [h2]
      calc (6 : ℝ) * (2 * 2049 ^ 2) * 256 ≤ 2.718 ^ 23 * 1.4 := by norm_num
        _ ≤ _ := by
          gcongr
          linarith [Real.exp_one_gt_d9]
    have h4 : (0 : ℝ) < 2 ^ k := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h4.le
    push_cast
    linarith
  · have h1 : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm (Real.log 256), Real.exp_nat_mul,
      Real.exp_log (by norm_num), show (256 : ℝ) ^ j = (16 ^ j) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    simp only [radii]
    push_cast
    calc (2 : ℝ) * (2 * (1024 * 16 ^ j) + 1) ^ (3 - 1) ≤ 2 * (2049 * 16 ^ j) ^ 2 := by
          norm_num only
          gcongr
          linarith
      _ = _ := by ring

variable {N : ℕ} [NeZero N]

theorem visits_gap_le (hN : 2 ∣ N) {K : ℕ} (hK : 2 * K < N) (j : ℕ) {x y : Torus 3 N}
    (h : gaps j ≤ torusDist x y) : visits K x y ≤ 0.04375 * (1 / 4) ^ j := by
  have h1 : 1 ≤ 16 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h1' : (1 : ℝ) ≤ 16 ^ j := by exact_mod_cast h1
  refine (visits_far_le_ret hN (a := 448 * 16 ^ j) hK ?_).trans
    ((sum_ret_three_le (by omega) _).trans ?_)
  · rw [gaps] at h
    omega
  have h2 : 21 * 4 ^ j ≤ √(((448 * 16 ^ j : ℕ) : ℝ) - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    linarith
  calc 0.9186 / √(((448 * 16 ^ j : ℕ) : ℝ) - 1) ≤ 0.9186 / (21 * 4 ^ j) := by gcongr
    _ = 0.9186 / 21 * (1 / 4) ^ j := by rw [one_div, inv_pow]; field_simp
    _ ≤ _ := by gcongr; norm_num

theorem green_le (hN : 2 ∣ N) (hN3 : 3 ≤ N) {K k : ℕ} (hK : 2 * K < N)
    {s : Fin (2 ^ k) → Fin 2 → Torus 3 N} (hs : ∀ a, Function.Injective (s a))
    (hsep : Apart gaps s) :
    StatMech.Cubic.green K (Energy.ind (sites s)) ≤ 3.52 * #(sites s) := by
  have h := sum_ret_three (K + 1)
  refine (green_family_le (by norm_num) hs (fun j ↦ by unfold gaps; positivity) hsep K
    (ρ₀ := 2.0853) (ρ := 1.252) (Ψ := 0.0875) (ψ := fun j ↦ 0.04375 * (1 / 4) ^ j)
    (fun x ↦ ?_) (fun x y hxy ↦ ?_) (fun j x y hxy ↦ visits_gap_le hN hK j hxy)
    (fun j ↦ by positivity) fun k ↦ ?_).trans ?_
  · linarith [visits_self_le hN K hK x]
  · have h1 := visits_ne_le hN hN3 K hK hxy
    norm_num at h1 h ⊢
    linarith
  · have h1 (j : ℕ) : (2 : ℝ) ^ j * (0.04375 * (1 / 4) ^ j) = 0.04375 * (1 / 2) ^ j := by
      rw [mul_left_comm, ← mul_pow]
      norm_num
    simp only [h1, ← mul_sum]
    have h2 : ∑ j ∈ range k, (1 / 2 : ℝ) ^ j ≤ 2 :=
      (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) summable_geometric_two).trans_eq
        tsum_geometric_two
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    norm_num

end Three

/-- The transition in dimension three, with a stretched exponential of exponent `1 / 4`. -/
theorem stretched_three {q : ℕ} [NeZero q] (hq : 10 ^ 20 ≤ q) :
    StretchedDiscontinuous 3 q (1 / 4) := by
  have h := stretched_of_radii (d := 3) (q := q) (R := Three.radii) (m := 4) (C₀ := 64)
    (by norm_num) (by norm_num) (by norm_num) Three.radii_le (κ := 0.005 * (2 : ℕ)) (by norm_num)
    fun β hβ ho l k ↦ freeArm_le hβ (torusArm_frequently_le (g := 3.52) (H := 11.7) (by norm_num)
      le_rfl (by simp [Three.radii]) Three.radii_step
      (fun j ↦ by unfold Three.gaps; positivity) (by norm_num)
      (fun N _ K k s h1 h2 h3 h4 h5 ↦ Three.green_le h1 h2 h3 h4 h5) Three.count_le
      (by have := log_colors hq; norm_num; linarith) hβ ho k) l
  exact_mod_cast h

end StatMech.Cubic.Sparse
