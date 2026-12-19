module

public import StatMech.CFT.Reflection.Words
public import StatMech.CFT.ThermalPair
import Mathlib.Tactic.FinCases

/-!
# The Cayley chart and circle reflection

The Cayley map has no pole in the open disk, so the vacuum and arbitrary disk
words are defined even at the origin. For nonzero sites, the ratio of the length
scales at a point and at its circle reflection gives the radial metric.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS
open ThermalPair

def cayley : Mobius where
  a := Complex.I
  b := Complex.I
  c := -1
  d := 1
  det_ne := by simp [← two_mul, Complex.I_ne_zero]

theorem cayley_denom {x : ℂ} (hx : ‖x‖ < 1) : cayley.denom x ≠ 0 := by
  have h : x ≠ 1 := by rintro rfl; simp at hx
  simpa [cayley, Mobius.denom, sub_eq_neg_add] using sub_ne_zero.mpr h.symm

theorem cayley_upper {x : ℂ} (hx : ‖x‖ < 1) : 0 < (cayley.apply x).im := by
  have h : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).mpr hx
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  rw [Mobius.apply, Complex.div_im, ← sub_div]
  rw [Complex.normSq_eq_norm_sq]
  refine div_pos ?_ (pow_pos (norm_pos_iff.mpr (cayley_denom hx)) _)
  simp [cayley, Mobius.denom]
  nlinarith

theorem reflected_denom {x : ℂ} (h : x ≠ 0) :
    cayley.denom (reflect x) = -conj (cayley.denom x) / conj x := by
  have hz : conj x ≠ 0 := by simpa using h
  simp [cayley, Mobius.denom, reflect]
  field_simp

theorem reflected_denom_ne {x : ℂ} (hx : ‖x‖ < 1) (h : x ≠ 0) :
    cayley.denom (reflect x) ≠ 0 := by
  rw [reflected_denom h]
  exact div_ne_zero (neg_ne_zero.mpr (by simpa using cayley_denom hx)) (by simpa using h)

theorem cayley_reflect {x : ℂ} (h : x ≠ 0) :
    cayley.apply (reflect x) = conj (cayley.apply x) := by
  have hz : conj x ≠ 0 := by simpa using h
  have hn : cayley.a * reflect x + cayley.b = -conj (cayley.a * x + cayley.b) / conj x := by
    simp [cayley, reflect]
    field_simp
  rw [Mobius.apply, hn, reflected_denom h, div_div_div_cancel_right₀ hz, neg_div_neg_eq,
    Mobius.apply, map_div₀]

theorem reflected_scale {x : ℂ} (hx : ‖x‖ < 1) (h : x ≠ 0) :
    cayley.jac x ^ ((2 : ℝ) / 15) * cayley.jac (reflect x) ^ ((-2 : ℝ) / 15) =
      ‖x‖ ^ ((-4 : ℝ) / 15) := by
  have hj : cayley.jac (reflect x) = cayley.jac x * ‖x‖ ^ 2 := by
    rw [Mobius.jac, reflected_denom h, norm_div, norm_neg, Complex.norm_conj,
      Complex.norm_conj, div_pow, div_div_eq_mul_div, Mobius.jac]
    ring
  have hp := cayley.jac_pos (cayley_denom hx)
  rw [hj, Real.mul_rpow hp.le (sq_nonneg _), ← mul_assoc, ← Real.rpow_add hp,
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

theorem scale_cancel {x : ℂ} (hx : ‖x‖ < 1) :
    cayley.jac x ^ ((2 : ℝ) / 15) * cayley.jac x ^ ((-2 : ℝ) / 15) = 1 := by
  rw [← Real.rpow_add (cayley.jac_pos (cayley_denom hx))]
  norm_num

end StatMech.ThreeState.OS
