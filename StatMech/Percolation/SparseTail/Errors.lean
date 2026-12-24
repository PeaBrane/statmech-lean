module

public import StatMech.Percolation.SparseTail.Scales

/-!
# The sum of the errors

The error terms for the first block are bounded by powers of `r`, except for the term of the
defective points. This term is at most a constant times `κ`, since the cube has `O(r)` long steps
and the probability of a defective point is at most `κ / (√r digits r)`.

* `TailScales.exists_error_lt`: the sum of the errors.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.Excess.TailScales

/-- **The sum of the errors.** If the probability `ρ` of a defective point is at most
`κ / (√r digits r)` for a small `κ`, then the sum of all errors is small. -/
theorem exists_error_lt {c₁ δ τ C v₀ ε : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hv₀ : 0 < v₀) (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ c₁ * r →
      ∀ ρ v : ℝ, ρ ≤ κ / (√r * digits r) → v₀ ≤ v →
        4 * √k / δ * (Real.exp (-(2 : ℝ) ^ ((digits r : ℝ) / 2)) +
          digits r / τ * (ρ + 32 * digits r * (C / (r : ℝ) ^ 4)) + k *
            (Real.exp (-(v / 8 * 2 ^ digits r)) + 256 * (C / (r : ℝ) ^ 4) / v)) < ε := by
  set C' := 1 + 32 * C / τ + c₁ * (1 + 256 * C / v₀) with hC'
  have hC'₀ : 0 < C' := by positivity
  set X := 4 * √c₁ / δ * (1 / τ + C') with hX
  have hX₀ : 0 < X := by positivity
  refine ⟨ε / (2 * X), by positivity, ?_⟩
  set κ := ε / (2 * X) with hκ
  have hκ₀ : 0 < κ := by positivity
  filter_upwards [eventually_digits_le_log, eventually_log_le_sqrt one_pos,
    tendsto_log_natCast.eventually_ge_atTop 1, tendsto_log_natCast.eventually_ge_atTop (16 / v₀),
    eventually_ge_atTop 2, tendsto_sqrt_natCast.eventually_ge_atTop (1 / κ)]
    with r h₁ h₂ h₃ h₄ hr h₅ k hk ρ v hρ hv
  rw [one_mul] at h₂
  rw [div_le_iff₀ hv₀] at h₄
  rw [div_le_iff₀ hκ₀] at h₅
  set m := digits r with hm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (digits_pos r)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr₀ : (0 : ℝ) < r := by linarith
  have hs₀ : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr₀
  have hss : √(r : ℝ) * √r = r := Real.mul_self_sqrt hr₀.le
  have hr₄ : 1 / (r : ℝ) ^ 4 ≤ 1 / r * (1 / r) := by
    rw [one_div_mul_one_div_rev]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (r : ℝ) * r = r ^ 2 := by ring
      _ ≤ r ^ 4 := pow_le_pow_right₀ hr₁ (by norm_num)
  have hv₁ : 0 < v := hv₀.trans_le hv
  have e₁ : Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 2)) ≤ 1 / r := by
    refine (Real.exp_le_exp.mpr (neg_le_neg ((le_self_pow₀ h₃ two_ne_zero).trans
      (sq_log_le hr)))).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log hr₀, one_div]
  have e₂ : Real.exp (-(v / 8 * 2 ^ m)) ≤ 1 / r * (1 / r) := by
    have h₆ : 2 * Real.log r ≤ v / 8 * 2 ^ m := by
      calc 2 * Real.log r = 16 / 8 * Real.log r := by ring
        _ ≤ Real.log r * v₀ / 8 * Real.log r := by gcongr
        _ = v₀ / 8 * Real.log r ^ 2 := by ring
        _ ≤ v / 8 * 2 ^ m := by
            gcongr
            exact sq_log_le_two_pow hr
    refine (Real.exp_le_exp.mpr (neg_le_neg h₆)).trans_eq ?_
    rw [two_mul, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hr₀, one_div]
  have hmm : (m : ℝ) * m ≤ r := by
    rw [← hss]
    exact mul_le_mul (h₁.trans h₂) (h₁.trans h₂) hm₀.le hs₀.le
  have e₃ : m / τ * (ρ + 32 * m * (C / (r : ℝ) ^ 4)) ≤ κ / √r / τ + 32 * C / τ * (1 / r) := by
    have h₆ : m * ρ ≤ κ / √r := by
      refine (mul_le_mul_of_nonneg_left hρ hm₀.le).trans_eq ?_
      field_simp
    have h₇ : (m : ℝ) * m * (1 / (r : ℝ) ^ 4) ≤ 1 / r := by
      calc (m : ℝ) * m * (1 / (r : ℝ) ^ 4) ≤ r * (1 / r * (1 / r)) :=
            mul_le_mul hmm hr₄ (by positivity) hr₀.le
        _ = 1 / r := by field_simp
    calc m / τ * (ρ + 32 * m * (C / (r : ℝ) ^ 4))
        = m * ρ / τ + 32 * C / τ * (m * m * (1 / (r : ℝ) ^ 4)) := by ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h₆ hτ.le)
          (mul_le_mul_of_nonneg_left h₇ (by positivity))
  have e₄ : k * (Real.exp (-(v / 8 * 2 ^ m)) + 256 * (C / (r : ℝ) ^ 4) / v) ≤
      c₁ * (1 + 256 * C / v₀) * (1 / r) := by
    have h₆ : 256 * (C / (r : ℝ) ^ 4) / v ≤ 256 * C / v₀ * (1 / r * (1 / r)) := by
      calc 256 * (C / (r : ℝ) ^ 4) / v = 256 * C / v * (1 / (r : ℝ) ^ 4) := by ring
        _ ≤ 256 * C / v₀ * (1 / r * (1 / r)) := by gcongr
    calc k * (Real.exp (-(v / 8 * 2 ^ m)) + 256 * (C / (r : ℝ) ^ 4) / v)
        ≤ c₁ * r * (1 / r * (1 / r) + 256 * C / v₀ * (1 / r * (1 / r))) :=
          mul_le_mul hk (add_le_add e₂ h₆) (by positivity) (by positivity)
      _ = _ := by field_simp
  have e₅ : 1 / (r : ℝ) ≤ κ / √r := by
    rw [div_le_div_iff₀ hr₀ hs₀, one_mul]
    calc √(r : ℝ) ≤ √r * (√r * κ) := le_mul_of_one_le_right hs₀.le h₅
      _ = κ * r := by rw [← mul_assoc, hss, mul_comm]
  have e₆ : Real.exp (-(2 : ℝ) ^ ((m : ℝ) / 2)) + m / τ * (ρ + 32 * m * (C / (r : ℝ) ^ 4)) +
      k * (Real.exp (-(v / 8 * 2 ^ m)) + 256 * (C / (r : ℝ) ^ 4) / v) ≤
        κ / √r * (1 / τ + C') := by
    have h₆ := mul_le_mul_of_nonneg_left e₅ hC'₀.le
    calc _ ≤ 1 / r + (κ / √r / τ + 32 * C / τ * (1 / r)) + c₁ * (1 + 256 * C / v₀) * (1 / r) :=
          add_le_add (add_le_add e₁ e₃) e₄
      _ = κ / √r / τ + C' * (1 / r) := by
          rw [hC']
          ring
      _ ≤ κ / √r / τ + C' * (κ / √r) := by linarith
      _ = _ := by ring
  have hk' : √(k : ℝ) ≤ √c₁ * √r := by
    rw [← Real.sqrt_mul hc₁.le]
    exact Real.sqrt_le_sqrt hk
  calc _ ≤ 4 * √k / δ * (κ / √r * (1 / τ + C')) := mul_le_mul_of_nonneg_left e₆ (by positivity)
    _ ≤ 4 * (√c₁ * √r) / δ * (κ / √r * (1 / τ + C')) := by gcongr
    _ = κ * X := by
        rw [hX]
        field_simp
    _ = ε / 2 := by
        rw [hκ]
        field_simp
    _ < ε := half_lt_self hε

end StatMech.Excess.TailScales
