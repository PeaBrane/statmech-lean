module

public import StatMech.CFT.Reflection.SpinWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Leading coefficient of the equal-charge pair

Reflect the origin through the Cayley chart. The factors involving its image
cancel the three local scales, leaving one power of the separation.
-/
public section
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS

private theorem origin_distance_sq {x : ℂ} (hx : ‖x‖ < 1) :
    ‖conj (cayley.apply 0) - cayley.apply x‖ ^ 2 = cayley.jac 0 * cayley.jac x := by
  have h : conj (cayley.apply 0) - cayley.apply x =
      -(cayley.a * cayley.d - cayley.b * cayley.c) / cayley.denom x := by
    rw [show cayley.apply 0 = Complex.I by simp [cayley, Mobius.apply, Mobius.denom],
      Complex.conj_I, Mobius.apply, sub_div' (cayley_denom hx)]
    simp only [cayley, Mobius.denom]
    ring
  rw [h, norm_div, norm_neg, div_pow, Mobius.jac, Mobius.jac, show cayley.denom 0 = 1 by
    simp [cayley, Mobius.denom], norm_one]
  ring

private theorem overlap_factor (p : domain) :
    multiplier originSite * multiplier (sites p) *
        threeFactor ![conj (cayley.apply 0), cayley.apply p.val.1, cayley.apply p.val.2] =
      ‖p.val.1 - p.val.2‖ ^ ((-2 : ℝ) / 15) := by
  let x := p.val.1
  let y := p.val.2
  have hx : ‖x‖ < 1 := p.property.1
  have hy : ‖y‖ < 1 := p.property.2.1
  have h₀ := cayley.jac_pos (cayley_denom (show ‖(0 : ℂ)‖ < 1 by simp))
  have h₁ := cayley.jac_pos (cayley_denom hx)
  have h₂ := cayley.jac_pos (cayley_denom hy)
  let j := cayley.jac 0 * (cayley.jac x * cayley.jac y)
  have hj : 0 < j := mul_pos h₀ (mul_pos h₁ h₂)
  have hm : multiplier originSite * multiplier (sites p) = j ^ ((2 : ℝ) / 15) := by
    rw [multiplier, Fin.prod_univ_one, multiplier, Fin.prod_univ_two]
    unfold j
    rw [Real.mul_rpow h₀.le (mul_pos h₁ h₂).le, Real.mul_rpow h₁.le h₂.le]
    rfl
  have he : ‖conj (cayley.apply 0) - cayley.apply x‖ *
      ‖conj (cayley.apply 0) - cayley.apply y‖ * ‖cayley.apply x - cayley.apply y‖ =
      j * ‖x - y‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, origin_distance_sq hx, origin_distance_sq hy,
      cayley.norm_sub_sq (cayley_denom hx) (cayley_denom hy)]
    unfold j
    ring
  rw [hm, threeFactor]
  change j ^ ((2 : ℝ) / 15) * (‖conj (cayley.apply 0) - cayley.apply x‖ *
    ‖conj (cayley.apply 0) - cayley.apply y‖ * ‖cayley.apply x - cayley.apply y‖) ^
    ((-2 : ℝ) / 15) = _
  rw [he, Real.mul_rpow hj.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hj,
    show (2 : ℝ) / 15 + -2 / 15 = 0 by norm_num, Real.rpow_zero, one_mul]

/-- The opposite origin spin pairs with two equal charges with the normalized
three-point coefficient. The insertion sites may include the origin. -/
theorem spin_overlap (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) (a : Bool) (p : domain) :
    ⟪originSpin A G (!a), diskVec A G (fun _ ↦ a) (sites p)⟫_ℂ =
      (↑(A.K * ‖p.val.1 - p.val.2‖ ^ ((-2 : ℝ) / 15)) : ℂ) := by
  let X := upperWord (fun _ ↦ !a) (chart originSite)
  let Y := upperWord (fun _ ↦ a) (chart (sites p))
  let z : Fin 3 → ℂ := ![conj (cayley.apply 0), cayley.apply p.val.1, cayley.apply p.val.2]
  have hs : (signs X Y : Fin 3 → Bool) = fun _ ↦ a := by
    funext i
    fin_cases i
    · exact Bool.not_not a
    · rfl
    · rfl
  have hp : (points X Y : Fin 3 → ℂ) = z := by
    funext i
    fin_cases i <;> rfl
  have hi : Function.Injective z := hp ▸ points_injective X Y
  have ht : gram A.F X Y = ↑(A.K * threeFactor z) := by
    change A.F 3 (signs X Y) (points X Y) = _
    rw [hs, hp, ← A.triple z hi]
    cases a
    · exact A.laws.reverse (fun _ : Fin 3 ↦ true) hi
    · rfl
  rw [originSpin, diskVec, diskVec, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    G.inner, ht, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← overlap_factor p]
  apply congrArg Complex.ofReal
  unfold z
  ring

end StatMech.ThreeState.OS
