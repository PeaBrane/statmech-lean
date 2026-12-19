module

public import StatMech.CFT.ThermalPair.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Extending the radial pair action

An operator on centered pairs extends by the identity on the vacuum line and by
zero on the orthogonal complement of both sectors. This gives the reflection laws
for pair words without prescribing a physical action on other spin words.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace StatMech.ThreeState.ThermalPair.PairSpace
open RadialGap

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}
  {F : Correlations} (R : PairSpace F W K)

/-- The vacuum is orthogonal to the entire centered sector. -/
theorem vacuum_orthogonal (w : H) : ⟪R.Ω, R.ι w⟫_ℂ = 0 := by
  have h : (innerSL ℂ R.Ω).comp R.ι.toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext_on R.total
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    change ⟪R.Ω, R.ι (W x y)⟫_ℂ = 0
    rw [R.centered _ _ hx hy hxy, inner_sub_right, R.mean hx hy hxy, inner_smul_right, R.unit,
      mul_one, sub_self]
  exact DFunLike.congr_fun h w

variable [CompleteSpace H] [CompleteSpace K]

/-- Adjoin the vacuum projection to an operator on the centered pair sector. -/
def extend (D : H →L[ℂ] H) : K →L[ℂ] K :=
  InnerProductSpace.rankOne ℂ R.Ω R.Ω +
    R.ι.toContinuousLinearMap.comp (D.comp R.ι.toContinuousLinearMap.adjoint)

theorem extend_vacuum (D : H →L[ℂ] H) : R.extend D R.Ω = R.Ω := by
  have h : R.ι.toContinuousLinearMap.adjoint R.Ω = 0 := by
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact R.vacuum_orthogonal w
  rw [extend, add_apply, InnerProductSpace.rankOne_apply, R.unit,
    one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, map_zero,
    map_zero, add_zero]

theorem extend_pair (D : H →L[ℂ] H) (w : H) : R.extend D (R.ι w) = R.ι (D w) := by
  have h : R.ι.toContinuousLinearMap.adjoint (R.ι w) = w :=
    DFunLike.congr_fun R.ι.adjoint_comp_self w
  rw [extend, add_apply, InnerProductSpace.rankOne_apply,
    R.vacuum_orthogonal, zero_smul, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h]
  rfl

/-- A spectral action scaling the centered pairs gives a reflected pair model.
No compatibility with higher words in the ambient space is required. -/
def toReflection (S : Spectrum H)
    (h : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → ∀ r : ℝ, 0 < r → r < 1 →
      S.D r (W x y) = (↑(r ^ ((4 : ℝ) / 15)) : ℂ) • W (r * x) (r * y)) :
    Reflection S F W K where
  ι := R.ι
  Ω := R.Ω
  word := R.word
  base := R.base
  unit := R.unit
  two := R.two
  four := R.four
  continuous := R.continuous
  centered := R.centered
  total := R.total
  dil r := R.extend (S.D r)
  fix r _ _ := R.extend_vacuum (S.D r)
  restrict r _ _ w := (R.extend_pair (S.D r) w).symm
  scale x y hx hy hxy r hr hr' := by
    have hh (z : ℂ) (hz : ‖z‖ < 1) : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hz hr).trans (by simpa using hr')
    have hne := (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hr.ne')).ne hxy
    rw [eq_add_of_sub_eq (R.centered _ _ hx hy hxy).symm, map_add, map_smul, R.extend_vacuum,
      R.extend_pair, h x y hx hy hxy r hr hr', map_smul, R.centered _ _ (hh x hx) (hh y hy) hne,
      smul_sub, smul_smul, ← Complex.ofReal_mul, vacuum_scaled _ _ hr, sub_add_cancel]

end StatMech.ThreeState.ThermalPair.PairSpace
