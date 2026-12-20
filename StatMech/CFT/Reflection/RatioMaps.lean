module

public import StatMech.CFT.Reflection.Turn
public import StatMech.CFT.Reflection.PairKernel
import Mathlib.Tactic.Ring

/-!
# Invariance of the reflected cross ratio under disk automorphisms

The two numerator differences and the two reflected denominator factors acquire
the same product of local factors. No point needs to avoid the origin.
-/
public section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS

variable {a x y u v : ℂ}

private theorem turn_sub (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    turn a x - turn a y =
      (1 - conj a * a) * (x - y) / ((1 + conj a * x) * (1 + conj a * y)) := by
  rw [turn, turn, div_sub_div _ _ (turn_den ha hx) (turn_den ha hy)]
  ring

private theorem turn_mixed (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 - conj (turn a x) * turn a y =
      (1 - conj a * a) * (1 - conj x * y) / (conj (1 + conj a * x) * (1 + conj a * y)) := by
  have h : conj (1 + conj a * x) ≠ 0 := star_ne_zero.mpr (turn_den ha hx)
  rw [turn, turn, map_div₀, div_mul_div_comm, one_sub_div (mul_ne_zero h (turn_den ha hy))]
  simp only [map_add, map_one, map_mul, starRingEnd_self_apply]
  ring

theorem diskRatio_turn (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    diskRatio (turn a x) (turn a y) (turn a u) (turn a v) = diskRatio x y u v := by
  have hd : 1 - conj a * a ≠ 0 := by
    simpa [sub_eq_add_neg] using turn_den ha (show ‖-a‖ < 1 by simpa)
  have hc : conj (1 - conj a * a) = 1 - conj a * a := by simp [mul_comm]
  have hxy : conj ((1 + conj a * x) * (1 + conj a * y)) ≠ 0 :=
    star_ne_zero.mpr (mul_ne_zero (turn_den ha hx) (turn_den ha hy))
  have he : conj (1 + conj a * y) * (1 + conj a * u) *
      (conj (1 + conj a * x) * (1 + conj a * v)) =
      conj ((1 + conj a * x) * (1 + conj a * y)) * ((1 + conj a * u) * (1 + conj a * v)) := by
    rw [map_mul]
    ring
  rw [diskRatio, ← map_sub, turn_sub ha hx hy, map_div₀, map_mul, hc, map_sub,
    turn_sub ha hu hv, turn_mixed ha hy hu, turn_mixed ha hx hv, div_mul_div_comm,
    div_mul_div_comm, he, div_div_div_cancel_right₀
      (mul_ne_zero hxy (mul_ne_zero (turn_den ha hu) (turn_den ha hv))),
    mul_mul_mul_comm (1 - conj a * a) _ (1 - conj a * a),
    mul_mul_mul_comm (1 - conj a * a) _ (1 - conj a * a),
    mul_div_mul_left _ _ (mul_ne_zero hd hd)]
  rfl

theorem diskRatio_rot {s : ℂ} (hs : ‖s‖ = 1) (x y u v : ℂ) :
    diskRatio (s * x) (s * y) (s * u) (s * v) = diskRatio x y u v := by
  have h : conj s * s = 1 := by simp [Complex.conj_mul', hs]
  rw [diskRatio, map_mul, map_mul, ← mul_sub, ← mul_sub, mul_mul_mul_comm,
    mul_mul_mul_comm (conj s) (conj y), mul_mul_mul_comm (conj s) (conj x), h,
    one_mul, one_mul, one_mul]
  rfl

end StatMech.ThreeState.OS
