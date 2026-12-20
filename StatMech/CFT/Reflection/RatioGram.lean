module

public import StatMech.CFT.Reflection.PairKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reflected pairs with a fixed cross ratio

The distance factors in the two normalized pairs cancel the vacuum contribution and
reduce the four-point term to a function of a single complex parameter.
-/
public section
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair

private theorem reflected_ratio {x y : ℂ} (h : Interior x y) (u v : ℂ) :
    spinRatio ![reflect y, reflect x, u, v] = diskRatio x y u v := by
  have hx : conj x ≠ 0 := by simpa using h.fst
  have hy : conj y ≠ 0 := by simpa using h.snd
  change ((conj y)⁻¹ - (conj x)⁻¹) * (u - v) /
    (((conj y)⁻¹ - u) * ((conj x)⁻¹ - v)) = _
  rw [← mul_div_mul_left _ _ (mul_ne_zero hy hx), diskRatio]
  congr 1 <;> field_simp

private theorem ratio_factor (z : Fin 4 → ℂ) :
    (↑(‖spinRatio z‖ ^ ((4 : ℝ) / 15)) : ℂ) =
      ↑(‖z 0 - z 1‖ ^ ((4 : ℝ) / 15)) * ↑(‖z 2 - z 3‖ ^ ((4 : ℝ) / 15)) *
        FourCharts.primary.factor z := by
  simp only [FourCharts.primary]
  rw [spinRatio, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    norm_mul (z 0 - z 1), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    neg_div, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]

private theorem unit_vacuum {x y : ℂ} (h : x ≠ y) :
    (↑(‖x - y‖ ^ ((4 : ℝ) / 15)) : ℂ) * ↑(vacuum x y) = 1 := by
  rw [← Complex.ofReal_mul, vacuum, ← Real.rpow_add (norm_sub_pos_iff.mpr h),
    show (4 : ℝ) / 15 + -4 / 15 = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one]

variable (I : SquareBox.ArmInput) {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H} (R : PairSpace I.F W K)

include R

private theorem unitPair_gram {x y u v : ℂ} (h : Interior x y) (k : Interior u v) :
    ⟪unitPair W x y, unitPair W u v⟫_ℂ =
      ↑(‖diskRatio x y u v‖ ^ ((4 : ℝ) / 15)) *
        (I.F 4 (fourWord 1) ![reflect y, reflect x, u, v] /
          FourCharts.primary.factor ![reflect y, reflect x, u, v]) - 1 := by
  have hm : (↑(‖x - y‖ ^ ((4 : ℝ) / 15)) : ℂ) * ↑(metric x y) =
      ↑(‖reflect y - reflect x‖ ^ ((4 : ℝ) / 15)) := by
    have hv : 0 < vacuum (reflect y) (reflect x) :=
      Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h.reflect_ne) _
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne')
    rw [mul_assoc, ← Complex.ofReal_mul, h.vacuum_reflect, unit_vacuum h.ne,
      unit_vacuum h.reflect_ne]
  let z := ![reflect y, reflect x, u, v]
  have hf : (↑(‖spinRatio z‖ ^ ((4 : ℝ) / 15)) : ℂ) =
      ↑(‖reflect y - reflect x‖ ^ ((4 : ℝ) / 15)) * ↑(‖u - v‖ ^ ((4 : ℝ) / 15)) *
        FourCharts.primary.factor z := ratio_factor z
  rw [unitPair, unitPair, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    R.gram h k, Complex.ofReal_mul, ← reflected_ratio h, hf, ← hm,
    mul_assoc _ (FourCharts.primary.factor _) _, mul_div_cancel₀ _
      (FourCharts.primary.nonzero _ (matrix_injective h k))]
  rw [← mul_assoc, mul_sub, mul_mul_mul_comm _ _ (↑(vacuum x y) : ℂ) _,
    unit_vacuum h.ne, unit_vacuum k.ne]
  ring

/-- Two normalized pair Gram entries agree whenever their disk cross ratios agree. -/
theorem unitPair_inner_eq {x y u v X Y U V : ℂ} (h : Interior x y) (k : Interior u v)
    (h' : Interior X Y) (k' : Interior U V) (he : diskRatio x y u v = diskRatio X Y U V) :
    ⟪unitPair W x y, unitPair W u v⟫_ℂ = ⟪unitPair W X Y, unitPair W U V⟫_ℂ := by
  have he' := (reflected_ratio h u v).trans (he.trans (reflected_ratio h' U V).symm)
  rw [unitPair_gram I R h k, unitPair_gram I R h' k', he,
    MobiusCovariant.four_eq I.covariant (fourWord 1) (matrix_injective h k)
      (matrix_injective h' k') he']

end StatMech.ThreeState.OS
