module

public import StatMech.SpinGlass.PowerLaw.MetricData
public import StatMech.SpinGlass.PowerLaw.BondSeparation

/-! The uniform coefficients obtained from the two distance bounds at a metric split. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace StatMech.SpinGlass.PowerLaw.Metric

private theorem diameter_rpow {d H α : ℝ} (hd : 0 < d) (hH : 0 < H) (t : ℝ) :
    (H * exp (t / d)) ^ (-α / 2) = H ^ (-α / 2) * exp (-(α / (2 * d)) * t) := by
  rw [mul_rpow hH.le (exp_pos _).le, ← exp_mul]
  congr 2
  field_simp

/-- The lower comparison for the physical exponent of an edge in a narrow block. -/
theorem narrow_coefficient {d H α β k r θ t : ℝ} (hd : 0 < d) (hH : 0 < H)
    (hα : 0 ≤ α) (hβ : 0 < β) (hk : 0 ≤ k) (hr : 0 < r) (hw : r ≤ H * exp (t / d))
    (hθ : β * k * r ^ (-α / 2) ≤ θ) :
    k * H ^ (-α / 2) * exp (log β - α / (2 * d) * t) ≤ θ := by
  refine le_trans ?_ hθ
  calc
    _ = β * k * (H * exp (t / d)) ^ (-α / 2) := by
      rw [diameter_rpow hd hH, exp_sub, exp_log hβ, div_eq_mul_inv β, ← exp_neg]
      rw [neg_mul]
      ring
    _ ≤ β * k * r ^ (-α / 2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hw (by linarith)) (by positivity)

/-- The upper comparison uses the far-pair radius, including its slack. `C` is
the upper prefactor in the decay of the interaction. -/
theorem far_coefficient {d α β C r θ t : ℝ} (hd : 0 < d) (hα : 0 ≤ α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hr : exp ((1 - slack (α / (2 * d))) * t / d) ≤ r)
    (hθ : |θ| ≤ β * C * r ^ (-α / 2)) :
    |θ| ≤ C * exp (log β - α / (2 * d) * (1 - slack (α / (2 * d))) * t) := by
  refine hθ.trans ?_
  calc
    _ ≤ β * C * exp ((1 - slack (α / (2 * d))) * t / d) ^ (-α / 2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (exp_pos _) hr (by linarith))
        (by positivity)
    _ = _ := by
      have h : (1 - slack (α / (2 * d))) * t / d * (-α / 2) =
          -(α / (2 * d) * (1 - slack (α / (2 * d))) * t) := by
        field_simp
      rw [← exp_mul, h, exp_sub, exp_log hβ, div_eq_mul_inv β, ← exp_neg]
      ring

/-- Turn a positive lower bound on the exponent into the coefficient used in
`Slices.edges`. The mixture parameters and the lower decay prefactor can be
chosen before the temperature and the block scale. -/
theorem edge_coefficient {p K s L : ℝ} (hp : 0 < p) (hK : 0 < K) (hs : 0 < s) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ ∀ x θ : ℝ, L * exp (-x) ≤ θ →
      a / (1 + exp x) ≤ responseConstant (p * s ^ 2 / (16 * K ^ 2)) (s / 2) * min 1 θ := by
  let c := responseConstant (p * s ^ 2 / (16 * K ^ 2)) (s / 2)
  have hc : 0 < c := responseConstant_pos (by positivity) (by positivity)
  refine ⟨c * min 1 L, mul_pos hc (lt_min zero_lt_one hL), ?_⟩
  intro x θ hθ
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_min
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact (min_le_left _ _).trans (by linarith [exp_pos x])
  rw [div_le_iff₀ (by positivity)]
  refine (min_le_right _ _).trans ?_
  have hθ₀ := (mul_pos hL (exp_pos (-x))).le.trans hθ
  have hh : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h := mul_le_mul_of_nonneg_right hθ (exp_pos x).le
  rw [mul_assoc, hh, mul_one] at h
  linarith [mul_add θ 1 (exp x)]

/-- The variance available on a successful scaled bond suffices for a common
Gaussian coefficient. -/
theorem release_variance {θ v c s : ℝ} (hc : 0 ≤ c)
    (hvar : s ^ 2 ≤ v) (hrelease : c ≤ θ * s) :
    (c ^ 2).toNNReal ≤ (θ ^ 2).toNNReal * v.toNNReal := by
  have hv : 0 ≤ v := (sq_nonneg s).trans hvar
  change ((c ^ 2).toNNReal : ℝ) ≤ ↑((θ ^ 2).toNNReal * v.toNNReal)
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hv]
  calc
    c ^ 2 ≤ (θ * s) ^ 2 := pow_le_pow_left₀ hc hrelease _
    _ = θ ^ 2 * s ^ 2 := by ring
    _ ≤ θ ^ 2 * v := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)

end StatMech.SpinGlass.PowerLaw.Metric
