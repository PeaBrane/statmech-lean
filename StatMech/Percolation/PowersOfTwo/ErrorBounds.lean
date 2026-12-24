module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The error terms of the renormalization step

The bounds for the short and the long blocks are explicit expressions in the logarithm of the scale
`k` and in the numbers of binary digits. They are at most a constant times `(log k)^(-1/2)`, so
twice the bound is less than `(log k)^(-1/3)` for large `k`.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.Excess.ErrorBounds

variable {k x r m p Q δ Λ C₀ c' τ E F v η K₃ : ℝ}

/-- The error for the short blocks. -/
theorem short_le (hk : 1 ≤ k) (hx : 1 ≤ x) (hxk : x ^ 7 ≤ √k) (hr₀ : 0 ≤ r) (hr : r ≤ k)
    (hm₀ : 0 ≤ m) (hm : m ≤ Λ * x) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E)
    (hE : E ≤ 1 / k ^ 2) (hc' : 0 ≤ c') (hF₀ : 0 ≤ F) (hF : F ≤ c' / k) (hv : 0 < v)
    (hτ : 1 / v ≤ τ) :
    4 * √r / δ * (F + m ^ 4 * (C₀ * x / k) + 2 * m ^ 5 * Q * (1 / k ^ 4) +
      r * (E + 16 * Q * (1 / k ^ 4) / v)) ≤
      4 / δ * (c' + Λ ^ 4 * C₀ + 2 * Λ ^ 5 * Q + 1 + 16 * Q * τ) / x ^ 2 := by
  have hk₀ : 0 < k := by linarith
  have hx₀ : 0 < x := by linarith
  have hx5 : 1 ≤ x ^ 5 := one_le_pow₀ hx
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left (hm₀.trans hm) hx₀
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ 1 / v).trans hτ
  have hu : 1 / k ≤ x ^ 5 / k := by gcongr
  have hk4 : 1 / k ^ 4 ≤ 1 / k := by
    gcongr
    exact le_self_pow₀ hk (by norm_num)
  have h₁ : F ≤ c' * (x ^ 5 / k) := by
    refine hF.trans ?_
    rw [div_eq_mul_one_div]
    gcongr
  have h₂ : m ^ 4 * (C₀ * x / k) ≤ Λ ^ 4 * C₀ * (x ^ 5 / k) := by
    calc m ^ 4 * (C₀ * x / k) ≤ (Λ * x) ^ 4 * (C₀ * x / k) := by gcongr
      _ = _ := by ring
  have h₃ : 2 * m ^ 5 * Q * (1 / k ^ 4) ≤ 2 * Λ ^ 5 * Q * (x ^ 5 / k) := by
    calc 2 * m ^ 5 * Q * (1 / k ^ 4) ≤ 2 * (Λ * x) ^ 5 * Q * (1 / k) := by gcongr
      _ = _ := by ring
  have h₄ : r * E ≤ x ^ 5 / k := by
    calc r * E ≤ k * (1 / k ^ 2) := by gcongr
      _ = 1 / k := by field_simp
      _ ≤ _ := hu
  have h₅ : r * (16 * Q * (1 / k ^ 4) / v) ≤ 16 * Q * τ * (x ^ 5 / k) := by
    have hk3 : k * (1 / k ^ 4) ≤ 1 / k := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hk₀]
      nlinarith [one_le_pow₀ hk (n := 2), pow_pos hk₀ 2]
    calc r * (16 * Q * (1 / k ^ 4) / v) = 16 * Q * (1 / v) * (r * (1 / k ^ 4)) := by ring
      _ ≤ 16 * Q * τ * (k * (1 / k ^ 4)) := by gcongr
      _ ≤ 16 * Q * τ * (x ^ 5 / k) := by
          gcongr
          exact hk3.trans hu
  set S := c' + Λ ^ 4 * C₀ + 2 * Λ ^ 5 * Q + 1 + 16 * Q * τ with hS
  have hS₀ : 0 ≤ S := by positivity
  have hsum : F + m ^ 4 * (C₀ * x / k) + 2 * m ^ 5 * Q * (1 / k ^ 4) +
      r * (E + 16 * Q * (1 / k ^ 4) / v) ≤ S * (x ^ 5 / k) := by
    rw [mul_add, hS]
    linarith
  have hsq : √k * √k = k := Real.mul_self_sqrt hk₀.le
  have hsq₀ : 0 < √k := Real.sqrt_pos.mpr hk₀
  have h₆ : √k * (x ^ 5 / k) ≤ 1 / x ^ 2 := by
    have : √k * (x ^ 5 / k) = x ^ 5 / √k := by
      nth_rw 2 [← hsq]
      field_simp
    rw [this, div_le_div_iff₀ hsq₀ (by positivity)]
    linarith
  calc _ ≤ 4 * √k / δ * (S * (x ^ 5 / k)) := by gcongr
    _ = 4 / δ * S * (√k * (x ^ 5 / k)) := by ring
    _ ≤ 4 / δ * S * (1 / x ^ 2) := by gcongr
    _ = _ := by ring

/-- The error for the long blocks. -/
theorem long_le (hx : 1 ≤ x) (hxk : x ≤ k) (hp₀ : 0 ≤ p) (hp : p ≤ Λ * x) (hQ : 0 ≤ Q) (hδ : 0 < δ)
    (hC₀ : 0 ≤ C₀) (hE : E ≤ 1 / k ^ 2) (hv : 0 < v) (hτ : 1 / v ≤ τ) (hK₃ : 0 ≤ K₃)
    (hη₀ : 0 ≤ η) (hη : η ≤ K₃ / x ^ 2) (hE₀ : 0 ≤ E) :
    4 * √p / δ * (η + p * (2 * E + 32 * Q * (C₀ / x ^ 2) / v)) ≤
      4 / δ * √Λ * (K₃ + Λ * (2 + 32 * Q * C₀ * τ)) / √x := by
  have hx₀ : 0 < x := by linarith
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left (hp₀.trans hp) hx₀
  have hτ₀ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ 1 / v).trans hτ
  have hkx : 1 / k ^ 2 ≤ 1 / x ^ 2 := by gcongr
  have h₁ : 32 * Q * (C₀ / x ^ 2) / v ≤ 32 * Q * C₀ * τ * (1 / x ^ 2) := by
    calc 32 * Q * (C₀ / x ^ 2) / v = 32 * Q * C₀ * (1 / v) * (1 / x ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : p * (2 * E + 32 * Q * (C₀ / x ^ 2) / v) ≤
      Λ * (2 + 32 * Q * C₀ * τ) * (1 / x) := by
    calc p * (2 * E + 32 * Q * (C₀ / x ^ 2) / v)
        ≤ Λ * x * (2 * (1 / x ^ 2) + 32 * Q * C₀ * τ * (1 / x ^ 2)) := by
          have := hE.trans hkx
          gcongr
      _ = _ := by field_simp
  have h₃ : η ≤ K₃ * (1 / x) := by
    refine hη.trans ?_
    rw [div_eq_mul_one_div]
    gcongr
    exact le_self_pow₀ hx (by norm_num)
  have h₄ : √p ≤ √Λ * √x := by
    rw [← Real.sqrt_mul hΛ]
    exact Real.sqrt_le_sqrt hp
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx₀
  have h₅ : √x * (1 / x) = 1 / √x := by
    nth_rw 2 [← Real.mul_self_sqrt hx₀.le]
    field_simp
  calc _ ≤ 4 * (√Λ * √x) / δ * (K₃ * (1 / x) + Λ * (2 + 32 * Q * C₀ * τ) * (1 / x)) := by
        have h₆ : 0 ≤ p * (2 * E + 32 * Q * (C₀ / x ^ 2) / v) := by positivity
        gcongr
    _ = 4 / δ * √Λ * (K₃ + Λ * (2 + 32 * Q * C₀ * τ)) * (√x * (1 / x)) := by ring
    _ = _ := by
        rw [h₅]
        ring

/-- **The errors are small.** -/
theorem eventually_lt {κ : ℝ} (hκ : 0 < κ) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hC₀ : 0 ≤ C₀)
    (hc' : 0 ≤ c') (hτ₀ : 0 ≤ τ) :
    ∀ᶠ k : ℕ in atTop, ∀ r m p E F v : ℝ, 0 ≤ r → r ≤ k → 0 ≤ m → m ≤ Λ * Real.log k → 0 ≤ p →
      p ≤ Λ * Real.log k → 0 ≤ E → E ≤ Real.exp (-(κ * k)) → 0 ≤ F → F ≤ c' / k → 0 < v →
      1 / v ≤ τ →
      2 * (4 * √p / δ * (4 * √r / δ * (F + m ^ 4 * (C₀ * Real.log k / k) +
        2 * m ^ 5 * Q * (1 / (k : ℝ) ^ 4) + r * (E + 16 * Q * (1 / (k : ℝ) ^ 4) / v)) +
          p * (2 * E + 32 * Q * (C₀ / Real.log k ^ 2) / v))) < Real.log k ^ (-(1 / 3) : ℝ) := by
  set K₃ := 4 / δ * (c' + Λ ^ 4 * C₀ + 2 * Λ ^ 5 * Q + 1 + 16 * Q * τ) with hK₃
  set K₅ := 4 / δ * √Λ * (K₃ + Λ * (2 + 32 * Q * C₀ * τ)) with hK₅
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ k : ℕ in atTop, Real.log k ^ 7 ≤ √k := by
    have h := ((isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      one_pos).natCast_atTop
    filter_upwards [h, eventually_ge_atTop 1] with k hk hk₁
    have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow] at hk
    exact_mod_cast hk
  have h₂ : ∀ᶠ k : ℕ in atTop, 2 * K₅ < Real.log k ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hlog).eventually_gt_atTop _
  have h₃ : ∀ᶠ k : ℕ in atTop, 6 / κ ^ 3 ≤ k :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h₁, h₂, h₃, hlog.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with k h₁ h₂ h₃ h₄ h₅ r m p E F v hr₀ hr hm₀ hm hp₀ hp hE₀ hE hF₀ hF hv hτ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h₅
  have hk₀ : (0 : ℝ) < k := by linarith
  set x := Real.log k with hx
  have hx₀ : 0 < x := by linarith
  have hE' : E ≤ 1 / (k : ℝ) ^ 2 := by
    refine hE.trans ?_
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (κ * k) (by positivity) 3)
    rw [div_le_iff₀ (by positivity)] at h₃
    have : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith [pow_pos hk₀ 2]
  have hxk : x ≤ k := (Real.log_le_sub_one_of_pos hk₀).trans (by linarith)
  have hs := short_le (Q := Q) (τ := τ) hk h₄ h₁ hr₀ hr hm₀ hm hQ hδ hC₀ hE₀ hE' hc' hF₀ hF hv hτ
  have hl := long_le (Q := Q) (τ := τ) h₄ hxk hp₀ hp hQ hδ hC₀ hE' hv hτ (K₃ := K₃)
    (by positivity) (by positivity) hs hE₀
  refine (mul_le_mul_of_nonneg_left hl zero_le_two).trans_lt ?_
  have h₆ : x ^ (-(1 / 3) : ℝ) = x ^ (1 / 6 : ℝ) / √x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx₀]
    norm_num
  rw [h₆, ← mul_div_assoc]
  exact div_lt_div_of_pos_right h₂ (Real.sqrt_pos.mpr hx₀)

end StatMech.Excess.ErrorBounds
