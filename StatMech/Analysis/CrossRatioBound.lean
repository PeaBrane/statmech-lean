module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cross-product bound for entrywise perturbations of a rank-one matrix. -/
@[expose] public section
namespace StatMech

/-- The entry `x` lies within relative error `4 * δ` of `y`. -/
def RelativeEntry (δ x y : ℝ) : Prop :=
  (1 - 4 * δ) * y ≤ x ∧ x ≤ (1 + 4 * δ) * y

/-- Comparing cross products avoids division even when a row or column vanishes. -/
theorem relative_cross {δ a b c d p q u v : ℝ} (hd : 0 ≤ δ) (hs : δ ≤ 1 / 8)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ d)
    (h₁ : RelativeEntry δ a (p * u)) (h₂ : RelativeEntry δ b (p * v))
    (h₃ : RelativeEntry δ c (q * u)) (h₄ : RelativeEntry δ d (q * v)) :
    a * d ≤ (1 + 64 * δ) * (b * c) := by
  have hpos : 0 < 1 + 4 * δ := by linarith only [hd]
  have hpv := nonneg_of_mul_nonneg_right (hb.trans h₂.2) hpos
  have hqu := nonneg_of_mul_nonneg_right (hc.trans h₃.2) hpos
  have hfactor : (1 + 4 * δ) ^ 2 ≤ (1 + 64 * δ) * (1 - 4 * δ) ^ 2 := by
    have h₅ : 0 ≤ 1 - 8 * δ := by linarith only [hs]
    have h₆ : 0 ≤ 3 - 8 * δ := by linarith only [hs]
    linarith only [mul_nonneg (mul_nonneg hd h₅) h₆]
  calc
    a * d ≤ (1 + 4 * δ) * (p * u) * ((1 + 4 * δ) * (q * v)) :=
      mul_le_mul h₁.2 h₄.2 he (ha.trans h₁.2)
    _ = (1 + 4 * δ) ^ 2 * (p * v * (q * u)) := by ring
    _ ≤ (1 + 64 * δ) * (1 - 4 * δ) ^ 2 * (p * v * (q * u)) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hpv hqu)
    _ = (1 + 64 * δ) * ((1 - 4 * δ) * (p * v) * ((1 - 4 * δ) * (q * u))) := by ring
    _ ≤ (1 + 64 * δ) * (b * c) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h₂.1 h₃.1 (mul_nonneg (by linarith only [hs]) hqu) hb) (by linarith only [hd])

end StatMech
