module

public import StatMech.CFT.Reflection.WordMaps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Radial dilation in the upper half-plane

Factor a disk contraction as vertical shifts, inversions and a positive real scaling.
The denominator identity for the composite also gives the product of its local scales.
-/
public section
open Complex
namespace StatMech.ThreeState.OS

private theorem cayley_num {z : ℂ} (hz : ‖z‖ < 1) :
    cayley.apply z * cayley.denom z = I * z + I :=
  div_mul_cancel₀ _ (cayley_denom hz)

private theorem cayley_scale_den {z : ℂ} (hz : ‖z‖ < 1) {r t : ℝ}
    (he : (1 + (t : ℂ)) * r = 1 - t) :
    liftUp t (flipUp (cayley.apply z)) * (cayley.apply z * cayley.denom z) =
      -(1 + (t : ℂ)) * cayley.denom (r * z) := by
  have hw : cayley.apply z ≠ 0 := by
    intro h
    have hi := cayley_upper hz
    simp [h] at hi
  rw [liftUp, flipUp, add_mul, neg_mul, inv_mul_cancel_left₀ hw, cayley_num hz]
  simp only [cayley, Mobius.denom]
  linear_combination -z * he + (t : ℂ) * (z + 1) * I_sq

/-- A disk dilation transported to the upper half-plane, with the length factor
for each insertion. -/
theorem cayley_scaled (z : ℂ) (hz : ‖z‖ < 1) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    let t := (1-r)/(1+r)
    cayley.apply (r*z) = liftUp t ((1-t^2 : ℝ) * flipUp (liftUp t (flipUp (cayley.apply z)))) ∧
    r * cayley.jac (r*z) = cayley.jac z * (1 / ‖cayley.apply z‖ ^ 2) *
      (1 / ‖liftUp t (flipUp (cayley.apply z))‖ ^ 2) * (1-t^2) := by
  intro t
  have ht : 0 < t := div_pos (sub_pos.mpr hr') (by positivity)
  have hp : 0 < 1 + t := by positivity
  have he : (1+t) * r = 1-t := by
    have h : t * (1+r) = 1-r := div_mul_cancel₀ _ (by positivity)
    linear_combination h
  have he' : (1 + (t : ℂ)) * r = 1 - t := by exact_mod_cast he
  have hz' : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz.le).trans_lt hr'
  let v := liftUp t (flipUp (cayley.apply z))
  have hd : v * (cayley.apply z * cayley.denom z) = -(1 + (t : ℂ)) * cayley.denom (r*z) :=
    cayley_scale_den hz he'
  have hn : v * (cayley.apply z * cayley.denom z) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hp.ne')) (cayley_denom hz')
  constructor
  · have hv := left_ne_zero_of_mul hn
    apply mul_right_cancel₀ hn
    change cayley.apply (r*z) * (v * _) = ((↑(1-t^2 : ℝ) : ℂ) * -v⁻¹ + t * I) * (v * _)
    rw [add_mul, mul_assoc (↑(1-t^2 : ℝ) : ℂ), neg_mul, inv_mul_cancel_left₀ hv,
      hd, cayley_num hz, mul_left_comm (cayley.apply _), cayley_num hz',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    simp only [cayley, Mobius.denom]
    linear_combination -(1 + (t : ℂ)) * I * z * he'
  · have hnorm := congrArg norm hd
    rw [norm_mul, norm_mul, norm_mul, norm_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_of_nonneg hp.le] at hnorm
    rw [Mobius.jac, Mobius.jac, div_mul_div_comm, div_mul_div_comm, mul_one, mul_one,
      mul_comm (‖cayley.denom z‖ ^ 2), mul_comm _ (‖v‖ ^ 2), ← mul_pow, ← mul_pow, hnorm,
      mul_pow, div_mul_eq_mul_div, ← mul_div_assoc]
    have hscale : 1 - t ^ 2 = r * (1 + t) ^ 2 := by
      linear_combination -(1+t) * he
    rw [hscale, ← mul_assoc, mul_comm ((1+t)^2), mul_div_mul_right _ _ (pow_ne_zero 2 hp.ne'),
      mul_comm r]

end StatMech.ThreeState.OS
