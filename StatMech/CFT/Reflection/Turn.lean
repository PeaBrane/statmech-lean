module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disk automorphisms used to center the image of an affine disk map -/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS

def turn (a z : ℂ) : ℂ := (a + z) / (1 + conj a * z)

variable {a z w : ℂ}

theorem turn_den (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz.le).trans_lt ha
  intro he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

theorem turn_mem (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖turn a z‖ < 1 := by
  rw [turn, norm_div, div_lt_one (norm_pos_iff.mpr (turn_den ha hz))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  have hid : ‖1 + conj a * z‖ ^ 2 - ‖a + z‖ ^ 2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  exact sub_pos.mp (hid.symm ▸ mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha
    (by decide : (2 : ℕ) ≠ 0))) (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))))

theorem turn_neg_turn (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : turn (-a) (turn a z) = z := by
  have h := turn_den (show ‖-a‖ < 1 by simpa) (turn_mem ha hz)
  rw [turn, div_eq_iff h, turn, map_neg]
  have e := div_mul_cancel₀ (a+z) (turn_den ha hz)
  linear_combination e

theorem turn_ne (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : z ≠ w) :
    turn a z ≠ turn a w := by
  intro he
  exact h ((turn_neg_turn ha hz).symm.trans ((congrArg (turn (-a)) he).trans (turn_neg_turn ha hw)))

end StatMech.ThreeState.OS
