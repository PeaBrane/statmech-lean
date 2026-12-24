module

public import StatMech.Percolation.PowersOfTwo.OneDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Split pairs at the chosen scales

The bound for the density of split pairs at one distance, with the values of its two parameters that
the proof of the main theorem uses. At long distances the parameters are chosen in terms of a number
`G`, at short distances in terms of a number `H`. In the application `G` and `H` are powers of the
scale `k`, and the errors are smaller than `(log k)^(-2)` and `k^(-4)`.

* `split_long_le`, `split_short_le`: the two bounds.
* `eventually_long`, `eventually_short`: the errors for large `k`.
* `eventually_two_pow`: powers of `k` are smaller than `2^(k / 4)`.
-/
@[expose] public section
noncomputable section
open NNReal Filter Topology
namespace StatMech.Excess.ScaleBounds

variable {K : ℕ → ℝ≥0} {N R n M₁ d n₀ : ℕ} {G H M U x y ε κ Δ D₀ : ℝ}

theorem split_le (hK : Summable K) (hd : 0 < d) (hdN : d < N) (hU : 0 < U) (hUK : U ≤ K d / 2)
    (hM : 0 < M) (hM₁ : M ≤ M₁) (hn₀ : n₀ ≤ N) (h₁ : 1 / (K d * M) ≤ x) (h₂ : 1 / M ≤ x)
    (h₃ : 1 / (N * U) ≤ y) (h₄ : deficit K N - deficit K n₀ ≤ Δ) :
    splitDensity K N R n M₁ d ≤ 4 * (M * U) + 11 * √(3 * x) + n₀ / N + Δ * y := by
  have hκ : (0 : ℝ) < K d := by linarith
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h₅ : (2 + (K d : ℝ)) / (K d * M) ≤ 3 * x := by
    have : (2 + (K d : ℝ)) / (K d * M) = 2 * (1 / (K d * M)) + 1 / M := by field_simp
    linarith
  have h₆ : 0 ≤ deficit K N - deficit K n₀ := sub_nonneg.mpr (deficit_monotone hK hn₀)
  have h₇ : (deficit K N - deficit K n₀) / (N * U) ≤ Δ * y := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul h₄ h₃ (by positivity) (h₆.trans h₄)
  have h₈ := Real.sqrt_le_sqrt h₅
  have := splitDensity_le (R := R) (n := n) hK hd hdN hU hUK hM hM₁ hn₀
  linarith

/-- **Long distances.** The parameters are `M = d / G³` and `U = κ G² / (2 d)`. -/
theorem split_long_le (hK : Summable K) (hd : 0 < d) (hdN : d < N) (hdM : d ≤ M₁) (hn₀ : n₀ ≤ N)
    (hG : 1 ≤ G) (hκ : 0 < κ) (h₁ : κ * G ^ 4 ≤ d * K d) (h₂ : G ^ 4 ≤ d)
    (h₃ : (d : ℝ) / N ≤ 2 / G ^ 3) (h₄ : (n₀ : ℝ) / N ≤ ε)
    (h₅ : deficit K N - deficit K n₀ ≤ Δ) :
    splitDensity K N R n M₁ d ≤
      2 * κ / G + 11 * √(3 * (1 / κ + 1) / G) + ε + Δ * (4 / (κ * G ^ 5)) := by
  have hG₀ : 0 < G := by linarith
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hKd : 0 < (d : ℝ) * K d := (by positivity : 0 < κ * G ^ 4).trans_le h₁
  have hK₀ : (0 : ℝ) < K d := pos_of_mul_pos_right hKd hd₀.le
  have h := split_le (R := R) (n := n) hK hd hdN (M := d / G ^ 3) (U := κ * G ^ 2 / (2 * d))
    (x := (1 / κ + 1) / G) (y := 4 / (κ * G ^ 5)) (Δ := Δ) (M₁ := M₁) (by positivity) ?_
    (by positivity) ?_ hn₀ ?_ ?_ ?_ h₅
  · have e₁ : 4 * (d / G ^ 3 * (κ * G ^ 2 / (2 * d))) = 2 * κ / G := by
      field_simp
      norm_num
    rw [e₁, ← mul_div_assoc] at h
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
    have := mul_le_mul_of_nonneg_left this hκ.le
    linarith
  · refine (div_le_self hd₀.le (one_le_pow₀ hG)).trans (Nat.cast_le.mpr hdM)
  · have e₁ : (K d : ℝ) * (d / G ^ 3) = d * K d / G ^ 3 := by ring
    have e₂ : κ * G ≤ d * K d / G ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [e₁]
    calc 1 / (d * K d / G ^ 3) ≤ 1 / (κ * G) := one_div_le_one_div_of_le (by positivity) e₂
      _ = 1 / κ / G := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have e₂ : G ≤ d / G ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc 1 / (d / G ^ 3) ≤ 1 / G := one_div_le_one_div_of_le hG₀ e₂
      _ ≤ _ := by
        gcongr
        have : 0 < 1 / κ := by positivity
        linarith
  · calc 1 / (N * (κ * G ^ 2 / (2 * d))) = d / N * (2 / (κ * G ^ 2)) := by field_simp
      _ ≤ 2 / G ^ 3 * (2 / (κ * G ^ 2)) := by gcongr
      _ = _ := by field_simp; norm_num

/-- **Short distances.** The parameters are `M = D₀ H²` and `U = 1 / (H³ D₀)`. -/
theorem split_short_le (hK : Summable K) (hd : 0 < d) (hdN : d < N) (hdD : d ≤ D₀) (hn₀ : n₀ ≤ N)
    (hH : 1 ≤ H) (hκ : 0 < κ) (hκH : 2 ≤ κ * H ^ 3) (hM₁ : D₀ * H ^ 2 ≤ M₁) (h₁ : κ ≤ d * K d)
    (h₃ : D₀ / N ≤ 2 / H ^ 4) (h₄ : (n₀ : ℝ) / N ≤ ε)
    (h₅ : deficit K N - deficit K n₀ ≤ Δ) :
    splitDensity K N R n M₁ d ≤ (4 + 11 * √(3 * (1 / κ + 1))) / H + ε + Δ * (2 / H) := by
  have hH₀ : 0 < H := by linarith
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hD₀ : 0 < D₀ := hd₀.trans_le hdD
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hKD : κ ≤ D₀ * K d := h₁.trans (mul_le_mul_of_nonneg_right hdD (K d).2)
  have hK₀ : (0 : ℝ) < K d := pos_of_mul_pos_right (hκ.trans_le h₁) hd₀.le
  have h := split_le (R := R) (n := n) hK hd hdN (M := D₀ * H ^ 2) (U := 1 / (H ^ 3 * D₀))
    (x := (1 / κ + 1) / H ^ 2) (y := 2 / H) (Δ := Δ) (M₁ := M₁) (by positivity) ?_
    (by positivity) hM₁ hn₀ ?_ ?_ ?_ h₅
  · have e₁ : 4 * (D₀ * H ^ 2 * (1 / (H ^ 3 * D₀))) = 4 / H := by field_simp
    have e₂ : √(3 * ((1 / κ + 1) / H ^ 2)) = √(3 * (1 / κ + 1)) / H := by
      rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq hH₀.le]
    rw [e₁, e₂] at h
    rw [add_div, mul_div_assoc]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hKD (by positivity : 0 ≤ H ^ 3)
    linarith
  · calc 1 / (K d * (D₀ * H ^ 2)) ≤ 1 / (κ * H ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have := mul_le_mul_of_nonneg_right hKD (by positivity : 0 ≤ H ^ 2)
          linarith
      _ = 1 / κ / H ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have hD₁ : 1 ≤ D₀ := le_trans (by exact_mod_cast hd) hdD
    calc 1 / (D₀ * H ^ 2) ≤ 1 / H ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hD₁)
      _ ≤ _ := by
        gcongr
        have : 0 < 1 / κ := by positivity
        linarith
  · calc 1 / (N * (1 / (H ^ 3 * D₀))) = D₀ / N * H ^ 3 := by field_simp
      _ ≤ 2 / H ^ 4 * H ^ 3 := by gcongr
      _ = _ := by field_simp

/-! ### Large scales -/

theorem eventually_log_pow_le (A : ℝ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, A * Real.log k ^ m ≤ (k : ℝ) ^ η := by
  have h := ((isLittleO_log_rpow_rpow_atTop (m : ℝ) hη).bound
    (by positivity : 0 < 1 / (|A| + 1))).natCast_atTop
  filter_upwards [h] with k hk
  have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hk
  have h₁ : A ≤ |A| + 1 := (le_abs_self A).trans (by linarith)
  have := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Real.log k ^ m)
  linarith

/-- The errors at long distances, with `G = k^η`. -/
theorem eventually_long (A₁ A₂ A₃ T : ℝ) (hA₃ : 0 ≤ A₃) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ ε t : ℝ, ε ≤ 1 / k → t ≤ T * Real.log k →
      A₁ / (k : ℝ) ^ η + 11 * √(A₂ / (k : ℝ) ^ η) + ε + A₃ * t / (k : ℝ) ^ η ≤
        1 / Real.log k ^ 2 := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_pow_le (4 * A₁) 2 hη, eventually_log_pow_le (44 ^ 2 * A₂) 4 hη,
    eventually_log_pow_le 4 2 one_pos, eventually_log_pow_le (4 * A₃ * T) 3 hη,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with k h₁ h₂ h₃ h₄ hx hk ε t hε ht
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set x := Real.log k
  set G := (k : ℝ) ^ η with hG
  have hG₀ : 0 < G := Real.rpow_pos_of_pos hk₀ _
  have hx₀ : 0 < x := by linarith
  rw [Real.rpow_one] at h₃
  have e₁ : A₁ / G ≤ 1 / (4 * x ^ 2) := by
    rw [div_le_div_iff₀ hG₀ (by positivity)]
    linarith
  have e₂ : 11 * √(A₂ / G) ≤ 1 / (4 * x ^ 2) := by
    have : √(A₂ / G) ≤ 1 / (44 * x ^ 2) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, one_pow, div_le_div_iff₀ hG₀ (by positivity)]
      linarith
    calc 11 * √(A₂ / G) ≤ 11 * (1 / (44 * x ^ 2)) := by gcongr
      _ = _ := by field_simp; norm_num
  have e₃ : ε ≤ 1 / (4 * x ^ 2) := hε.trans (one_div_le_one_div_of_le (by positivity) h₃)
  have e₄ : A₃ * t / G ≤ 1 / (4 * x ^ 2) := by
    rw [div_le_div_iff₀ hG₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A₃ * (4 * x ^ 2))
    linarith
  have e₅ : 1 / x ^ 2 = 4 * (1 / (4 * x ^ 2)) := by field_simp
  linarith

/-- The errors at short distances, with `H ≥ k^(c + 17 / 4)`. -/
theorem eventually_short (A₁ A₂ T c : ℝ) (hA₂ : 0 ≤ A₂) (hc : 0 ≤ c) :
    ∀ᶠ k : ℕ in atTop, ∀ H ε t : ℝ, (k : ℝ) ^ (c + 17 / 4) ≤ H → ε ≤ 1 / (k : ℝ) ^ 5 →
      t ≤ T * Real.log k →
      A₁ / H + ε + A₂ * t * (k : ℝ) ^ c / H ≤ 1 / (k : ℝ) ^ 4 := by
  filter_upwards [eventually_log_pow_le (3 * A₁) 0 (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_log_pow_le (3 * A₂ * T) 1 (by norm_num : (0 : ℝ) < 1 / 4), eventually_ge_atTop 3]
    with k h₁ h₂ hk H ε t hH hε ht
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  set P := (k : ℝ)
  have e₀ : P ^ (c + 17 / 4) = P ^ c * P ^ 4 * P ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast P 4, ← Real.rpow_add hk₀, ← Real.rpow_add hk₀]
    congr 1
    push_cast
    ring
  have hPc : 1 ≤ P ^ c := Real.one_le_rpow (by linarith) hc
  rw [e₀] at hH
  have hH₀ : 0 < H := lt_of_lt_of_le (by positivity) hH
  have e₁ : A₁ / H ≤ 1 / (3 * P ^ 4) := by
    rw [div_le_div_iff₀ hH₀ (by positivity)]
    rw [pow_zero, mul_one] at h₁
    have h₃ : P ^ 4 * P ^ (1 / 4 : ℝ) ≤ P ^ c * P ^ 4 * P ^ (1 / 4 : ℝ) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hPc
    have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ P ^ 4)
    linarith
  have e₂ : ε ≤ 1 / (3 * P ^ 4) := by
    refine hε.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have := mul_le_mul_of_nonneg_right hk₃ (by positivity : 0 ≤ P ^ 4)
    linarith
  have e₃ : A₂ * t * P ^ c / H ≤ 1 / (3 * P ^ 4) := by
    rw [div_le_div_iff₀ hH₀ (by positivity)]
    rw [pow_one] at h₂
    have h₃ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * A₂)
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans ((mul_assoc _ _ _).symm.le.trans h₂))
      (by positivity : 0 ≤ P ^ c * P ^ 4)
    linarith
  have e₅ : 1 / P ^ 4 = 3 * (1 / (3 * P ^ 4)) := by field_simp
  linarith

/-- Powers of `k` are smaller than `2^l` for `l ≥ k / 4`. -/
theorem eventually_two_pow (A r : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, k ≤ 4 * l → A * (k : ℝ) ^ r ≤ 2 ^ l := by
  have hlog : 0 < Real.log 2 / 4 := by
    have := Real.log_pos one_lt_two
    positivity
  have h := ((isLittleO_rpow_exp_pos_mul_atTop r hlog).bound
    (by positivity : 0 < 1 / (|A| + 1))).natCast_atTop
  filter_upwards [h] with k hk l hl
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hk
  have h₁ : A ≤ |A| + 1 := (le_abs_self A).trans (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (k : ℝ) ^ r)
  have h₃ : Real.exp (Real.log 2 / 4 * k) ≤ 2 ^ l := by
    have h₄ : (k : ℝ) ≤ 4 * l := by exact_mod_cast hl
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ l), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left h₄ hlog.le
    linarith
  linarith

end StatMech.Excess.ScaleBounds
