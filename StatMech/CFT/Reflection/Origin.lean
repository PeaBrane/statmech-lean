module

public import StatMech.CFT.Reflection.SpinWord

/-!
# Normalization and energy of the origin spin

The two points in the reflected Cayley chart are −i and i. Their separation
equals the local scale of the chart at zero, so the spin has unit norm.
-/
public section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

theorem originSpin_norm (a : Bool) : ‖originSpin A G a‖ = 1 := by
  let X := upperWord (fun _ ↦ a) (chart originSite)
  have hm : multiplier originSite = 2 ^ ((2 : ℝ) / 15) := by
    simp [multiplier, originSite, cayley, Mobius.jac, Mobius.denom, ← two_mul]
  let s : Fin 2 → Bool := signs X X
  let z : Fin 2 → ℂ := points X X
  have hs : s 0 ≠ s 1 := by
    change (!a) ≠ a
    cases a <;> decide
  have hp : ‖z 0 - z 1‖ = 2 := by
    change ‖conj (cayley.apply 0) - cayley.apply 0‖ = 2
    rw [norm_sub_rev]
    simp [cayley, Mobius.apply, Mobius.denom, ← two_mul]
  have ht : gram A.F X X = ↑((2 : ℝ) ^ ((-4 : ℝ) / 15)) := by
    change A.F 2 s z = _
    rw [A.base.two s z (points_injective X X), ite_eq_right hs, hp]
  have h : ⟪originSpin A G a, originSpin A G a⟫_ℂ = 1 := by
    have h₂ : (0 : ℝ) < 2 := by norm_num
    rw [originSpin, diskVec, inner_smul_left, inner_smul_right, Complex.conj_ofReal, G.inner,
      ht, hm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add h₂, ← Real.rpow_add h₂]
    norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  simp

theorem originSpin_energy (S : RadialGap.Spectrum G.H) (h : OnWords A G S) (a : Bool)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    S.D r (originSpin A G a) = (↑(r ^ (2 / 15 : ℝ) : ℝ) : ℂ) • originSpin A G a := by
  have he : dilSites originSite r hr hr' = originSite := by
    apply Subtype.ext
    funext i
    exact mul_zero _
  rw [originSpin, h _ _ r hr hr', radVec_eq A G _ _ hr hr', he, pow_one]

end StatMech.ThreeState.OS
