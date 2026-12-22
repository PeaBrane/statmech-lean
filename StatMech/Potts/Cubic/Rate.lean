module

public import StatMech.Potts.Cubic.Critical
public import StatMech.Potts.Cubic.Tree
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.IntervalCases

/-!
# The exponential rate per path site

`rate` collects the entropy of the leaf paths, the cost of their open edges and the energy of
the surrounding spins. `rate_lt` shows that it is negative up to the critical coupling, uniformly
in the dimension `d ≥ 100` and the number of colors `q ≥ 3`.

After the logarithm is replaced by `log (J / q)` plus a small linear term, the tangent of `log` at
the largest allowed `J` leaves a quadratic inequality. It is checked separately for `3 ≤ q ≤ 12`,
and by one bound that is linear in `log q` for `q ≥ 13`.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

variable {d q : ℕ}

/-- Exponential rate per path site, before errors that vanish with the auxiliary parameters. -/
def rate (d q : ℕ) (J θ : ℝ) : ℝ :=
  (1 - 1 / (leafLength d : ℝ)) *
      Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
        Real.exp ((1 - 1 / q) * J / (2 * d)) / q)
    + 1 / (leafLength d : ℝ) * Real.log (2 * d / ((2 * d - 1) * q)) + 0.0075 + (1 - 1 / q) * J * θ +
    if J / (2 * d) < 0.028 then
      1.55 * J ^ 2 / (q * (2 * d)) + (1 - 1 / q) * J / 2 *
        (0.0050 + max 0 (1.51 - J / (q - 1)) * 0.12563)
    else (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563)

/-! ### Certified logarithms -/

private theorem log_le_of_pow {y t : ℝ} (k : ℕ) (hy : 0 < y) (ht : t ≤ k)
    (h : y ≤ (1 - t / k) ^ k) : Real.log y ≤ -t :=
  (Real.log_le_iff_le_exp hy).2 (h.trans (Real.one_sub_div_pow_le_exp_neg ht))

private theorem log_le_of_exp {x : ℝ} (m n : ℕ) (hx : 0 < x) (hm : 0 < m)
    (h : x ^ m ≤ 2.7182818283 ^ n) : Real.log x ≤ n / m := by
  have h1 : x ^ m ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)
  have h2 := (Real.log_le_iff_le_exp (pow_pos hx m)).2 h1
  rw [Real.log_pow] at h2
  rw [le_div_iff₀ (by exact_mod_cast hm)]
  linarith

/-- The tangent of the logarithm at the right endpoint of the range of `J`. -/
private theorem log_tangent {J J₀ Q l : ℝ} (hJ : 0 < J) (hJ₀ : 0 < J₀) (hQ : 0 < Q)
    (h : Real.log (J₀ / Q) ≤ l) : Real.log (J / Q) ≤ l + J / J₀ - 1 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hJ hJ₀)
  rw [Real.log_div hJ.ne' hJ₀.ne'] at h1
  rw [Real.log_div hJ₀.ne' hQ.ne'] at h
  rw [Real.log_div hJ.ne' hQ.ne']
  linarith

/-! ### The logarithm of the edge weight -/

private theorem weight_pos {M Q J a : ℝ} (hM : 200 ≤ M) (hQ : 3 ≤ Q) (hJ : 0 < J) :
    0 < (M - 1) * (1 - Real.exp (-J / M)) * Real.exp (a * J / M) / Q := by
  have h1 : Real.exp (-J / M) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h2 : 0 < M - 1 := by linarith
  have h3 : 0 < 1 - Real.exp (-J / M) := by linarith
  positivity

private theorem log_weight_le {M Q J a : ℝ} (hM : 200 ≤ M) (hQ : 3 ≤ Q) (hJ : 0 < J)
    (ha : 0 ≤ a) :
    Real.log ((M - 1) * (1 - Real.exp (-J / M)) * Real.exp (a * J / M) / Q) ≤
      Real.log (J / Q) + a * J / 200 := by
  have hM0 : 0 < M := by linarith
  have h1 : 1 - Real.exp (-J / M) ≤ J / M := by
    have := Real.add_one_le_exp (-J / M)
    rw [neg_div] at this ⊢
    linarith
  have h2 : (M - 1) * (1 - Real.exp (-J / M)) ≤ J := by
    calc (M - 1) * (1 - Real.exp (-J / M)) ≤ (M - 1) * (J / M) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ M * (J / M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = J := by field_simp
  have h3 : (M - 1) * (1 - Real.exp (-J / M)) * Real.exp (a * J / M) / Q ≤
      J / Q * Real.exp (a * J / M) := by
    rw [div_mul_eq_mul_div]
    gcongr
  have h4 := Real.log_le_log (weight_pos hM hQ hJ) h3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
  have h5 : a * J / M ≤ a * J / 200 := by gcongr
  linarith

/-- For three colors the factor `2 * d - 1` pays for the exponential tilt. -/
private theorem log_weight_three {M J : ℝ} (hM : 200 ≤ M) (hJ : 0 < J) (hJ3 : J ≤ 2.8615) :
    Real.log ((M - 1) * (1 - Real.exp (-J / M)) * Real.exp ((1 - 1 / 3) * J / M) / 3) ≤
      Real.log (J / 3) := by
  have hM0 : 0 < M := by linarith
  refine Real.log_le_log (weight_pos hM le_rfl hJ) ?_
  gcongr
  obtain ⟨u, hu⟩ : ∃ u, u = J / (3 * M) := ⟨_, rfl⟩
  have hJu : J = 3 * M * u := by rw [hu]; field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 0.005 := by
    rw [hu, div_le_iff₀ (by positivity)]
    linarith
  have e1 : -J / M = -(3 * u) := by rw [hJu]; field_simp
  have e2 : (1 - 1 / 3) * J / M = 2 * u := by rw [hJu]; field_simp; ring
  rw [e1, e2]
  have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
  have h2 : (1 - Real.exp (-(3 * u))) * Real.exp (2 * u) = Real.exp (2 * u) - Real.exp (-u) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    ring_nf
  have h3 : Real.exp (2 * u) ≤ 1 / (1 - u) ^ 2 := by
    have h4 : Real.exp (2 * u) = 1 / Real.exp (-u) ^ 2 := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [h4]
    have : 0 < 1 - u := by linarith
    gcongr
  have hw : 0 < 1 - u := by linarith
  have h5 : (M - 1) * (1 / (1 - u) ^ 2 - (1 - u)) ≤ 3 * M * u := by
    have : 1 / (1 - u) ^ 2 - (1 - u) = (3 * u - 3 * u ^ 2 + u ^ 3) / (1 - u) ^ 2 := by
      field_simp
      ring
    rw [this, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h6 : 0 ≤ u * (3 - 3 * M * u + 2 * M * u ^ 2 - 3 * u + u ^ 2) := by
      refine mul_nonneg hu0.le ?_
      have : 0 ≤ M * u ^ 2 := by positivity
      nlinarith [sq_nonneg u]
    nlinarith
  rw [mul_assoc, h2, hJu]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h5
  linarith

/-! ### Uniform bounds in the dimension -/

/-- The energy term, with the dimension replaced by its smallest value. -/
private theorem energy_le {M Q J : ℝ} (hM : 200 ≤ M) (hQ : 3 ≤ Q) (hJ : 0 < J)
    (hJQ : J ≤ 1.51 * (Q - 1)) :
    1.55 * J ^ 2 / (Q * M) + (1 - 1 / Q) * J / 2 *
        (0.0050 + max 0 (1.51 - J / (Q - 1)) * 0.12563) ≤
      (1 - 1 / Q) * J / 2 * (0.0050 + 1.51 * 0.12563) - 0.055065 * (J ^ 2 / Q) := by
  have hQ1 : 0 < Q - 1 := by linarith
  have h1 : 0 ≤ 1.51 - J / (Q - 1) := by
    rw [sub_nonneg, div_le_iff₀ hQ1]
    exact hJQ
  rw [max_eq_right h1]
  have h2 : 1.55 * J ^ 2 / (Q * M) ≤ 1.55 * J ^ 2 / (Q * 200) := by gcongr
  refine (add_le_add_left h2 _).trans (le_of_eq ?_)
  field_simp
  ring

/-- Reduction to a bound `U` on the logarithm and a bound `S` on the energy term. -/
private theorem rate_le (hd : 100 ≤ d) (hq : 3 ≤ q) {J θ U S : ℝ} (hJ : 0 < J)
    (hθ1 : θ ≤ 0.00101) (hU : U ≤ 0)
    (hlog : Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
      Real.exp ((1 - 1 / q) * J / (2 * d)) / q) ≤ U)
    (hS : (if J / (2 * d) < 0.028 then
      1.55 * J ^ 2 / (q * (2 * d)) + (1 - 1 / q) * J / 2 *
        (0.0050 + max 0 (1.51 - J / (q - 1)) * 0.12563)
      else (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563) : ℝ) ≤ S) :
    rate d q J θ ≤ 0.999995 * U + 0.0075 + (1 - 1 / q) * J * 0.00101 + S := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (200000 : ℝ) ≤ leafLength d := by
    have : (leafLength d : ℝ) = 5 * (2 * d) ^ 2 := by simp [leafLength]
    rw [this]
    nlinarith
  have hn1 : 1 / (leafLength d : ℝ) ≤ 0.000005 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 : (1 - 1 / (leafLength d : ℝ)) * Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
      Real.exp ((1 - 1 / q) * J / (2 * d)) / q) ≤ 0.999995 * U := by
    refine (mul_le_mul_of_nonneg_left hlog (by linarith)).trans ?_
    nlinarith
  have h2 : 1 / (leafLength d : ℝ) * Real.log (2 * d / ((2 * d - 1) * q)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h3 : (0 : ℝ) < (2 * d - 1) * q := mul_pos (by linarith) (by linarith)
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one h3]
    nlinarith
  have ha : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h4 : (1 - 1 / (q : ℝ)) * J * θ ≤ (1 - 1 / q) * J * 0.00101 :=
    mul_le_mul_of_nonneg_left hθ1 (mul_nonneg ha hJ.le)
  unfold rate
  linarith

/-- The energy term is at most its value without the quadratic gain. -/
private theorem energy_crude (hd : 100 ≤ d) (hq : 3 ≤ q) {J : ℝ} (hJ : 0 < J)
    (hJQ : J ≤ 1.51 * (q - 1)) :
    (if J / (2 * d) < 0.028 then
      1.55 * J ^ 2 / (q * (2 * d)) + (1 - 1 / q) * J / 2 *
        (0.0050 + max 0 (1.51 - J / (q - 1)) * 0.12563)
      else (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563) : ℝ) ≤
      (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563) := by
  split_ifs
  · have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    refine (energy_le (by linarith) hq' hJ hJQ).trans ?_
    have : 0 ≤ J ^ 2 / (q : ℝ) := by positivity
    linarith
  · exact le_rfl

/-- The energy term when the edge parameter is small for every `d ≥ 100`. -/
private theorem energy_fine (hd : 100 ≤ d) (hq : 3 ≤ q) {J : ℝ} (hJ : 0 < J)
    (hJQ : J ≤ 1.51 * (q - 1)) (hJ5 : J < 5.6) :
    (if J / (2 * d) < 0.028 then
      1.55 * J ^ 2 / (q * (2 * d)) + (1 - 1 / q) * J / 2 *
        (0.0050 + max 0 (1.51 - J / (q - 1)) * 0.12563)
      else (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563) : ℝ) ≤
      (1 - 1 / q) * J / 2 * (0.0050 + 1.51 * 0.12563) - 0.055065 * (J ^ 2 / q) := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  rw [ite_eq_left (by rw [div_lt_iff₀ (by linarith)]; linarith)]
  exact energy_le (by linarith) hq' hJ hJQ

/-! ### The numerical inequalities -/

private theorem log_le {J : ℝ} (hd : 100 ≤ d) (hq : 3 ≤ q) (hJ : 0 < J) :
    Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
      Real.exp ((1 - 1 / q) * J / (2 * d)) / q) ≤
      Real.log (J / q) + (1 - 1 / q) * J / 200 := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  refine log_weight_le (by linarith) hq' hJ ?_
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

private theorem rate_three (hd : 100 ≤ d) {J θ : ℝ} (hJ : 0 < J) (hJ₀ : J ≤ 2.8615)
    (hθ1 : θ ≤ 0.00101) : rate d 3 J θ < -0.002 := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : Real.log (2.8615 / 3) ≤ -0.0471 :=
    log_le_of_pow 16 (by norm_num) (by norm_num) (by norm_num)
  have h1 := log_tangent hJ (by norm_num) (by norm_num) h0
  have h4 : J / 2.8615 ≤ 0.34947 * J := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h2 : Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
      Real.exp ((1 - 1 / 3) * J / (2 * d)) / 3) ≤ 0.34947 * J - 1.0471 := by
    linarith [log_weight_three (M := 2 * d) (by linarith) hJ hJ₀]
  have h3 := rate_le (q := 3) (θ := θ) (U := 0.34947 * J - 1.0471) hd le_rfl hJ hθ1
    (by linarith) (by exact_mod_cast h2)
    (energy_fine hd le_rfl hJ (by norm_num; linarith) (by linarith))
  refine h3.trans_lt ?_
  norm_num
  nlinarith [sq_nonneg (J - 2.8615)]

/-- A finite check at the right endpoint `J₀` gives the bound for `q ≤ 9`. -/
private theorem rate_small (hd : 100 ≤ d) (hq : 3 ≤ q) {J θ J₀ l : ℝ} (hJ : 0 < J) (hJ₀ : J ≤ J₀)
    (hθ1 : θ ≤ 0.00101) (h5 : J₀ < 5.6) (hQ : J₀ ≤ 1.51 * (q - 1)) (hl : Real.log (J₀ / q) ≤ l)
    (hU : l + (1 - 1 / q) * J₀ / 200 ≤ 0)
    (h : 0.999995 * (l + (1 - 1 / q) * J₀ / 200) + 0.0075 + (1 - 1 / q) * J₀ * 0.0983607 -
      0.055065 * (J₀ ^ 2 / q) < -0.002) : rate d q J θ < -0.002 := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < J₀ := hJ.trans_le hJ₀
  have ha : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h1 := (log_le hd hq hJ).trans
    (add_le_add_left (log_tangent hJ h0 (by linarith) hl) _)
  have hr : J / J₀ ≤ 1 := (div_le_one h0).2 hJ₀
  have haJ : (1 - 1 / (q : ℝ)) * J ≤ (1 - 1 / q) * J₀ := mul_le_mul_of_nonneg_left hJ₀ ha
  have haJ₀ : 0 ≤ (1 - 1 / (q : ℝ)) * J₀ := mul_nonneg ha h0.le
  have h3 := rate_le (θ := θ) hd hq hJ hθ1 (by linarith) h1
    (energy_fine hd hq hJ (hJ₀.trans hQ) (hJ₀.trans_lt h5))
  refine h3.trans_lt (lt_of_le_of_lt ?_ h)
  -- the quadratic gain changes by less than the tangent term
  have h4 : 0.055065 * (J₀ ^ 2 / q) - 0.055065 * (J ^ 2 / q) ≤ 0.999995 * (1 - J / J₀) := by
    have h6 : J₀ ^ 2 / q - J ^ 2 / q = (1 - J / J₀) * (J₀ * (J₀ + J) / q) := by
      field_simp
      ring
    have h7 : J₀ * (J₀ + J) / q ≤ 18 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 hr)
    rw [← mul_sub, h6]
    linarith
  linarith

/-- A finite check at the right endpoint `J₀`, without the quadratic gain. -/
private theorem rate_middle (hd : 100 ≤ d) (hq : 3 ≤ q) {J θ J₀ l : ℝ} (hJ : 0 < J) (hJ₀ : J ≤ J₀)
    (hθ1 : θ ≤ 0.00101) (hQ : J₀ ≤ 1.51 * (q - 1)) (hl : Real.log (J₀ / q) ≤ l)
    (h : 0.999995 * (l + (1 - 1 / q) * J₀ / 200) + 0.0075 + (1 - 1 / q) * J₀ * 0.0983607 <
      -0.002) : rate d q J θ < -0.002 := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < J₀ := hJ.trans_le hJ₀
  have ha : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h1 := (log_le hd hq hJ).trans
    (add_le_add_left (log_tangent hJ h0 (by linarith) hl) _)
  have hr : J / J₀ ≤ 1 := (div_le_one h0).2 hJ₀
  have haJ : (1 - 1 / (q : ℝ)) * J ≤ (1 - 1 / q) * J₀ := mul_le_mul_of_nonneg_left hJ₀ ha
  have haJ₀ : 0 ≤ (1 - 1 / (q : ℝ)) * J₀ := mul_nonneg ha h0.le
  have h3 := rate_le (θ := θ) hd hq hJ hθ1 (by linarith) h1
    (energy_crude hd hq hJ (hJ₀.trans hQ))
  refine h3.trans_lt (lt_of_le_of_lt ?_ h)
  linarith

private theorem rate_large (hd : 100 ≤ d) (hq : 13 ≤ q) {J θ : ℝ} (hJ : 0 < J)
    (hJq : J ≤ 2.480248 * Real.log q) (hθ1 : θ ≤ 0.00101) : rate d q J θ < -0.002 := by
  have hq' : (13 : ℝ) ≤ q := by exact_mod_cast hq
  have hq3 : 3 ≤ q := by lia
  have hs : 2.5 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 : Real.exp 2.5 ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h2 : Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
    have h3 : Real.exp 2.5 ≤ 13 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [h1]
      exact h2.trans (by norm_num)
    linarith
  have hJQ : J ≤ 1.51 * (q - 1) := by
    -- `log q ≤ q / 4 + log 4 - 1` leaves room at `q = 13`
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : Real.log 4 ≤ (7 : ℕ) / (5 : ℕ) :=
      log_le_of_exp 5 7 (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2
    linarith
  have hlJ : Real.log J ≤ 0.13534 * J + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < J / 7.389 by positivity)
    rw [Real.log_div hJ.ne' (by norm_num)] at h1
    have h2 : Real.log 7.389 ≤ (2 : ℕ) / (1 : ℕ) :=
      log_le_of_exp 1 2 (by norm_num) (by norm_num) (by norm_num)
    have h3 : J / 7.389 ≤ 0.13534 * J := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    norm_num at h2
    linarith
  have haJ : (1 - 1 / (q : ℝ)) * J ≤ J := by
    have : 0 ≤ 1 / (q : ℝ) * J := by positivity
    linarith
  have h1 : Real.log ((2 * d - 1) * (1 - Real.exp (-J / (2 * d))) *
      Real.exp ((1 - 1 / q) * J / (2 * d)) / q) ≤
      0.13534 * J + 1 - Real.log q + J / 200 := by
    have h2 := log_le hd hq3 hJ
    rw [Real.log_div hJ.ne' (by linarith)] at h2
    linarith
  have h3 := rate_le (θ := θ) hd hq3 hJ hθ1 (by linarith) h1 (energy_crude hd hq3 hJ hJQ)
  refine h3.trans_lt ?_
  linarith

variable [NeZero q]

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Up to the critical coupling the rate is negative, uniformly in `d ≥ 100` and `q ≥ 3`. -/
theorem rate_lt (hd : 100 ≤ d) (hq : 3 ≤ q) {J θ : ℝ} (hJ : 0 < J) (hJq : J ≤ 1.0001 * cap q)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 0.00101) : rate d q J θ < -0.002 := by
  have hbig (h6 : 6 ≤ q) : J ≤ 2.480248 * Real.log q := by
    have : cap q = 2.48 * Real.log q := by
      rw [cap, ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]
    rw [this] at hJq
    linarith
  rcases le_or_gt 13 q with h13 | h13
  · exact rate_large hd h13 hJ (hbig (by lia)) hθ1
  interval_cases q
  · refine rate_three hd hJ (hJq.trans ?_) hθ1
    norm_num [cap]
  · refine rate_small (J₀ := 3.3749) (l := -0.168) hd hq hJ (hJq.trans ?_) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num [cap]
  · refine rate_small (J₀ := 4.078) (l := -0.201) hd hq hJ (hJq.trans ?_) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num [cap]
  · have h := log_le_of_exp (x := (6 : ℕ)) 5 9 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig le_rfl
    norm_num at h h'
    refine rate_small (J₀ := 4.4645) (l := -0.29) hd hq hJ (by linarith) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num
  · have h := log_le_of_exp (x := (7 : ℕ)) 20 39 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_small (J₀ := 4.8365) (l := -0.36) hd hq hJ (by linarith) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num
  · have h := log_le_of_exp (x := (8 : ℕ)) 12 25 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_small (J₀ := 5.168) (l := -0.42) hd hq hJ (by linarith) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num
  · have h := log_le_of_exp (x := (9 : ℕ)) 5 11 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_small (J₀ := 5.4566) (l := -0.48) hd hq hJ (by linarith) hθ1 (by norm_num)
      (by norm_num) (log_le_of_pow 16 ?_ ?_ ?_) ?_ ?_ <;> norm_num
  · have h := log_le_of_exp (x := (10 : ℕ)) 13 30 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_middle (J₀ := 5.7237) (l := -0.554) hd hq hJ (by linarith) hθ1
      (by norm_num) (log_le_of_pow 64 ?_ ?_ ?_) ?_ <;> norm_num
  · have h := log_le_of_exp (x := (11 : ℕ)) 5 12 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_middle (J₀ := 5.9526) (l := -0.607) hd hq hJ (by linarith) hθ1
      (by norm_num) (log_le_of_pow 64 ?_ ?_ ?_) ?_ <;> norm_num
  · have h := log_le_of_exp (x := (12 : ℕ)) 2 5 (by norm_num) (by norm_num) (by norm_num)
    have h' := hbig (by norm_num)
    norm_num at h h'
    refine rate_middle (J₀ := 6.2007) (l := -0.65) hd hq hJ (by linarith) hθ1
      (by norm_num) (log_le_of_pow 64 ?_ ?_ ?_) ?_ <;> norm_num

end StatMech.Cubic
