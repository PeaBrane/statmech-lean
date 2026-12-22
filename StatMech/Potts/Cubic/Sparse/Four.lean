module

public import StatMech.Potts.Cubic.Sparse.Three

/-!
# Dimensions four to ninety-nine

Leaves of `d` sites and gaps `100 * d * (15 / 8) ^ j`, so radii grow like the number of leaves and
the decay is exponential. The Green function at the `j`th gap is split at time `200 d² 3 ^ j`.
Before that time a walk seldom gets so far, and after it the return probabilities are small.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse.Four

def gaps (d j : ℕ) : ℕ := ⌈100 * d * (15 / 8 : ℝ) ^ j⌉₊

def radii (d : ℕ) : ℕ → ℕ
  | 0 => d
  | j + 1 => 2 * radii d j + gaps d j

theorem le_gaps (d j : ℕ) : 100 * d * (15 / 8 : ℝ) ^ j ≤ gaps d j := Nat.le_ceil _

theorem gaps_pos {d : ℕ} (hd : 0 < d) (j : ℕ) : 0 < gaps d j := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact Nat.ceil_pos.mpr (by positivity)

theorem radii_step (d j : ℕ) : 2 * radii d j + gaps d j ≤ radii d (j + 1) := by
  rw [radii]

theorem radii_le_real (d k : ℕ) :
    (radii d k : ℝ) ≤ (801 * d + 1) * 2 ^ k - 800 * d * (15 / 8) ^ k - 1 := by
  induction k with
  | zero => simp only [radii, pow_zero]; linarith
  | succ k ih =>
    have h : (gaps d k : ℝ) ≤ 100 * d * (15 / 8 : ℝ) ^ k + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    simp only [radii, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have h1 : (0 : ℝ) ≤ d * (15 / 8) ^ k := by positivity
    linarith

theorem radii_le {d : ℕ} (hd : 0 < d) (k : ℕ) : radii d k ≤ 802 * d * 2 ^ k := by
  have h := radii_le_real d k
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (0 : ℝ) ≤ 800 * d * (15 / 8) ^ k := by positivity
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  have : (radii d k : ℝ) ≤ ((802 * d * 2 ^ k : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- The number of families, with cost `H` per site. -/
theorem count_le {d : ℕ} (hd : 4 ≤ d) {H : ℝ} (hH : 12836 * (d : ℝ) ^ 2 ≤ Real.exp H) (k : ℕ) :
    (familyCount d (2 * d * (2 * d - 1) ^ (d - 2)) (radii d) k : ℝ) ≤
      Real.exp (H * (d * 2 ^ k)) := by
  have hd1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp {x : ℝ} (hx : 0 < x) : Real.exp (d * Real.log x) = x ^ d := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have h := familyCount_le (d := d) (S := 2 * d * (2 * d - 1) ^ (d - 2)) (R := radii d)
    (σ := d * Real.log (2 * d)) (p := d * Real.log (3209 * d)) (r := d * Real.log 2)
    ?_ (fun j ↦ ?_) (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith)))
    (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) k
  · refine h.trans (Real.exp_le_exp.mpr ?_)
    have h1 : Real.log (2 * d) + Real.log (3209 * d) + Real.log 2 ≤ H := by
      rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity)
        (by norm_num), Real.log_le_iff_le_exp (by positivity)]
      exact le_trans (le_of_eq (by ring)) hH
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ k * d by positivity)
    linarith
  · rw [hexp (by linarith)]
    have h1 : 2 * d * (2 * d - 1) ^ (d - 2) ≤ (2 * d) ^ d := by
      calc 2 * d * (2 * d - 1) ^ (d - 2) ≤ 2 * d * (2 * d) ^ (d - 2) := by
            gcongr
            omega
        _ = (2 * d) ^ (d - 2 + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1
  · have h1 : (radii d (j + 1) : ℝ) ≤ 802 * d * (2 ^ j * 2) := by
      have := radii_le (show 0 < d by omega) (j + 1)
      rw [pow_succ] at this
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ d * 2 ^ j := by nlinarith
    have h4 : 1 ≤ radii d (j + 1) := by
      have : 0 < gaps d j := Nat.ceil_pos.mpr (by positivity)
      simp only [radii]
      omega
    have h4' : (1 : ℝ) ≤ radii d (j + 1) := by exact_mod_cast h4
    rw [Real.exp_add, hexp (by linarith), mul_assoc, mul_comm (Real.log 2), ← mul_assoc,
      show (d : ℝ) * j * Real.log 2 = d * Real.log (2 ^ j) by rw [Real.log_pow]; ring,
      hexp (by positivity), ← mul_pow]
    calc (2 : ℝ) * (2 * radii d (j + 1) + 1) ^ (d - 1)
        ≤ (2 * radii d (j + 1) + 1) * (2 * radii d (j + 1) + 1) ^ (d - 1) := by
          gcongr
          linarith
      _ = (2 * radii d (j + 1) + 1) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by
          gcongr
          linarith

/-! ### The Green function at the gaps -/

theorem exp_neg_le : Real.exp (-25) ≤ 1e-10 ∧ Real.exp (-(275 / 64)) ≤ 1 / 18 := by
  constructor
  · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    calc (1e-10 : ℝ)⁻¹ ≤ 2.718 ^ 25 := by norm_num
      _ ≤ Real.exp 1 ^ 25 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    calc (1 / 18 : ℝ)⁻¹ ≤ 2.718 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

/-- The bound for the Green function at the `j`th gap. -/
def reach (d j : ℕ) : ℝ := 2e-8 * d ^ 2 * (1 / 6) ^ j + 1 / 3168 * (1 / 3) ^ j

theorem reach_nonneg (d j : ℕ) : 0 ≤ reach d j := by unfold reach; positivity

variable {d N : ℕ} [NeZero N]

theorem visits_gap_le (hd : 4 ≤ d) (hN : 2 ∣ N) {K : ℕ} (hK : 2 * K < N) (j : ℕ) {x y : Torus d N}
    (h : gaps d j ≤ torusDist x y) : visits K x y ≤ reach d j := by
  have hd1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h3' : (1 : ℝ) ≤ 3 ^ j := by exact_mod_cast h3
  set L := 100 * d ^ 2 * 3 ^ j with hL
  have hLd : 100 * d ^ 2 ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hL0 : 1600 ≤ L := by nlinarith
  have hL' : (L : ℝ) = 100 * d ^ 2 * 3 ^ j := by rw [hL]; push_cast; ring
  have hgap := le_gaps d j
  have hgap0 : 0 < gaps d j := Nat.ceil_pos.mpr (by positivity)
  refine (visits_far_le (L := L) (by omega) hN hK (by omega) hgap0 h).trans (add_le_add ?_ ?_)
  · have h1 : 25 + 275 / 64 * (j : ℝ) ≤ (gaps d j : ℝ) ^ 2 / (4 * L) := by
      have h2 : 1 + (j : ℝ) * (11 / 64) ≤ (75 / 64) ^ j := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 11 / 64 by norm_num) j
        norm_num at this ⊢
        linarith
      have h4 : (100 * d * (15 / 8 : ℝ) ^ j) ^ 2 / (4 * L) = 25 * (75 / 64) ^ j := by
        rw [hL', mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
          show ((15 / 8 : ℝ) ^ 2) = 75 / 64 * 3 by norm_num,
          mul_pow (75 / 64 : ℝ) 3 j]
        generalize (75 / 64 : ℝ) ^ j = u
        field_simp
        ring
      calc 25 + 275 / 64 * (j : ℝ) ≤ 25 * (75 / 64) ^ j := by linarith
        _ = _ := h4.symm
        _ ≤ _ := by gcongr
    obtain ⟨e1, e2⟩ := exp_neg_le
    calc 2 * (L : ℝ) * Real.exp (-(gaps d j : ℝ) ^ 2 / (4 * L))
        ≤ 2 * L * (Real.exp (-25) * Real.exp (-(275 / 64)) ^ j) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, neg_div]
          gcongr
          linarith
      _ ≤ 2 * L * (1e-10 * (1 / 18) ^ j) := by gcongr
      _ = 2e-8 * d ^ 2 * (3 * (1 / 18)) ^ j := by rw [hL', mul_pow]; ring
      _ = 2e-8 * d ^ 2 * (1 / 6) ^ j := by norm_num
  · have hda : d ≤ 8 * L := by nlinarith
    refine (sum_ret_late_le hd (by omega) hda _).trans ?_
    have h5 : 99 * (d : ℝ) ^ 2 * 3 ^ j ≤ L - 1 := by
      rw [hL']
      nlinarith [mul_le_mul_of_nonneg_left h3' (sq_nonneg (d : ℝ))]
    calc (d : ℝ) ^ 2 / 32 / (L - 1) ≤ (d : ℝ) ^ 2 / 32 / (99 * (d : ℝ) ^ 2 * 3 ^ j) := by gcongr
      _ = _ := by rw [one_div_pow]; field_simp; norm_num

theorem sum_reach_le (d k : ℕ) :
    ∑ j ∈ range k, 2 ^ j * reach d j ≤ 3e-8 * d ^ 2 + 1 / 1056 := by
  have h1 (j : ℕ) : (2 : ℝ) ^ j * reach d j =
      2e-8 * d ^ 2 * (1 / 3) ^ j + 1 / 3168 * (2 / 3) ^ j := by
    rw [reach, mul_add, mul_left_comm, mul_left_comm (2 ^ j) (1 / 3168 : ℝ), ← mul_pow, ← mul_pow]
    norm_num
  have geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∑ j ∈ range k, r ^ j ≤ (1 - r)⁻¹ :=
    (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one h0 h1)).trans_eq (tsum_geometric_of_lt_one h0 h1)
  have h2 := geom (r := 1 / 3) (by norm_num) (by norm_num)
  have h3 := geom (r := 2 / 3) (by norm_num) (by norm_num)
  simp only [h1, sum_add_distrib, ← mul_sum]
  norm_num at h2 h3 ⊢
  nlinarith [sq_nonneg (d : ℝ)]

/-- The Green energy per site, in terms of a bound `c / d` for all returns. -/
theorem green_le (hd : 4 ≤ d) {c g : ℝ} (hc : ∀ b, ∑ l ∈ Ico 1 b, ret d l ≤ c / d)
    (hg : 3 / 2 - 1 / (2 * d) + c + d * (3e-8 * d ^ 2 + 1 / 1056) ≤ g)
    (hN : 2 ∣ N) (hN3 : 3 ≤ N) {K k : ℕ} (hK : 2 * K < N)
    {s : Fin (2 ^ k) → Fin d → Torus d N} (hs : ∀ a, Function.Injective (s a))
    (hsep : Apart (gaps d) s) :
    StatMech.Cubic.green K (Energy.ind (sites s)) ≤ g * #(sites s) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h := hc (K + 1)
  refine (green_family_le (by omega) hs (fun j ↦ Nat.ceil_pos.mpr (by positivity)) hsep K
    (ρ₀ := 1 + c / d) (ρ := 1 / (2 * d) + c / d) (fun x ↦ ?_) (fun x y hxy ↦ ?_)
    (fun j x y hxy ↦ visits_gap_le hd hN hK j hxy) (reach_nonneg d) (sum_reach_le d)).trans ?_
  · linarith [visits_self_le hN K hK x]
  · linarith [visits_ne_le hN hN3 K hK hxy]
  · refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hg) (Nat.cast_nonneg _)
    field_simp
    ring

/-- The decay at small order for one dimension, from its numerical data. -/
theorem of_numbers {q : ℕ} [NeZero q] (hq : 10 ^ 20 ≤ q) (hd : 4 ≤ d) {c g H : ℝ}
    (hc : ∀ b, ∑ l ∈ Ico 1 b, ret d l ≤ c / d) (hg1 : 1 ≤ g)
    (hg : 3 / 2 - 1 / (2 * d) + c + d * (3e-8 * d ^ 2 + 1 / 1056) ≤ g)
    (hH : 12836 * (d : ℝ) ^ 2 ≤ Real.exp H) (hrate : (H + 0.01) * g ≤ 45.9) :
    Discontinuous d q := by
  have hd1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hg0 : 0 < g := by linarith
  have hr : H + 0.01 ≤ 0.9979 / g * Real.log q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
    linarith [log_colors hq]
  have harm (β : ℝ) (hβ : 0 < β) (ho : order d q β ≤ 1 / 1000) (l k : ℕ) :
      freeArm d q β l (radii d k) ≤ q * Real.exp (-(0.005 * d) * 2 ^ k) := by
    have hd0 : 0 < d := by omega
    have hd2 : 2 ≤ d := by omega
    have h0 : d ≤ radii d 0 := by rw [radii]
    exact freeArm_le hβ (torusArm_frequently_le (n := d) (R := radii d) (D := gaps d) (g := g)
      (H := H) hd0 hd2 h0 (radii_step d) (gaps_pos hd0) hg1
      (fun N _ K k s h1 h2 h3 h4 h5 ↦ green_le hd hc hg h1 h2 h3 h4 h5) (count_le hd hH) hr hβ ho
      k) l
  have hR (k : ℕ) : radii d k ≤ 802 * d * (2 ^ k) ^ 1 := by
    rw [pow_one]
    exact radii_le (by omega) k
  have h := stretched_of_radii (d := d) (q := q) (R := radii d) (C₀ := 802 * d) (m := 1)
    (κ := 0.005 * d) (by omega) one_pos (by omega) hR (by positivity) harm
  rw [Nat.cast_one, div_one] at h
  exact stretchedDiscontinuous_one.mp h

theorem exp_low : (12836 * 9 ^ 2 : ℝ) ≤ Real.exp 13.9 := by
  have h1 : Real.exp 13.9 = Real.exp 1 ^ 13 * Real.exp 0.9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h2 : (2.4 : ℝ) ≤ Real.exp 0.9 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  rw [h1]
  calc (12836 * 9 ^ 2 : ℝ) ≤ 2.718 ^ 13 * 2.4 := by norm_num
    _ ≤ _ := by
      gcongr
      linarith [Real.exp_one_gt_d9]

theorem exp_high : (12836 * 99 ^ 2 : ℝ) ≤ Real.exp 18.7 := by
  have h1 : Real.exp 18.7 = Real.exp 1 ^ 18 * Real.exp 0.7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 0.7 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  rw [h1]
  calc (12836 * 99 ^ 2 : ℝ) ≤ 2.718 ^ 18 * 2 := by norm_num
    _ ≤ _ := by
      gcongr
      linarith [Real.exp_one_gt_d9]

/-- The transition in dimensions four to ninety-nine, with exponential decay. -/
theorem discontinuous {q : ℕ} [NeZero q] (hq : 10 ^ 20 ≤ q) (hd : 4 ≤ d) (hd99 : d ≤ 99) :
    Discontinuous d q := by
  have hd1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  rcases Nat.lt_or_ge d 10 with h | h
  · have hd9 : (d : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ h
    refine of_numbers hq hd (c := 1.472) (g := 3) (H := 13.9)
      (sum_ret_low hd (Nat.le_of_lt_succ h)) (by norm_num) ?_ ?_ (by norm_num)
    · have h1 : (d : ℝ) * (3e-8 * d ^ 2 + 1 / 1056) ≤ 9 * (3e-8 * 9 ^ 2 + 1 / 1056) := by gcongr
      have h2 : 0 ≤ (d : ℝ)⁻¹ := by positivity
      norm_num at h1 ⊢
      linarith
    · refine le_trans ?_ exp_low
      gcongr
  · have hd9 : (d : ℝ) ≤ 99 := by exact_mod_cast hd99
    refine of_numbers hq hd (c := 0.641) (g := 2.3) (H := 18.7)
      (sum_ret_high h hd99) (by norm_num) ?_ ?_ (by norm_num)
    · have h1 : (d : ℝ) * (3e-8 * d ^ 2 + 1 / 1056) ≤ 99 * (3e-8 * 99 ^ 2 + 1 / 1056) := by gcongr
      have h2 : 0 ≤ (d : ℝ)⁻¹ := by positivity
      norm_num at h1 ⊢
      linarith
    · refine le_trans ?_ exp_high
      gcongr

end StatMech.Cubic.Sparse.Four
