module

public import StatMech.CFT.Reflection.PairKernel
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Isometries from the normalized pair Gram kernel

Nonzero distance factors preserve the span. A substitution preserving the normalized
kernel therefore acts isometrically on the completed centered pair space.
-/
public section
open scoped InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {F : Correlations} {W : ℂ → ℂ → H} (R : PairSpace F W K)

omit [CompleteSpace H] in
include R in
theorem unitPair_dense :
    Dense (Submodule.span ℂ {w | ∃ x y : ℂ, Good x y ∧ unitPair W x y = w} : Set H) := by
  apply R.total.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
  have hn : (↑(‖x - y‖ ^ ((4 : ℝ) / 15)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _).ne'
  apply (Submodule.smul_mem_iff _ hn).mp
  exact Submodule.subset_span ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩

private theorem extend_gram {X : Type} (v w : X → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    (hg : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ (∀ i, T (v i) = w i) ∧
      ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let V := Finsupp.linearCombination ℂ v
  let U := Finsupp.linearCombination ℂ w
  have dense : DenseRange V := by
    rw [← Finsupp.range_linearCombination] at hd
    exact hd
  have gram (x y : X →₀ ℂ) : ⟪U x, U y⟫_ℂ = ⟪V x, V y⟫_ℂ := by
    simp only [V, U, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hg]
  have bound (x : X →₀ ℂ) : ‖U x‖ ≤ 1 * ‖V x‖ := by
    rw [one_mul]
    apply le_of_eq
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), gram]
  let T := U.extendOfNorm V
  have hv (x : X →₀ ℂ) : T (V x) = U x := LinearMap.extendOfNorm_eq dense ⟨1, bound⟩ x
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le dense zero_le_one bound, ?_, ?_⟩
  · intro i
    simpa [V, U] using hv (Finsupp.single i 1)
  intro x y
  refine dense.induction_on x (p := fun a ↦ ⟪T a, T y⟫_ℂ = ⟪a, y⟫_ℂ)
    (isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro i
  refine dense.induction_on y (p := fun b ↦ ⟪T (V i), T b⟫_ℂ = ⟪V i, b⟫_ℂ)
    (isClosed_eq (continuous_const.inner T.continuous) (continuous_const.inner continuous_id)) ?_
  intro j
  rw [hv, hv, gram]

include R in
/-- Gram invariance on normalized pairs gives an isometry, even for substitutions
whose action on generators has no specified inverse. -/
theorem unitPair_isometry (f : ℂ → ℂ)
    (hg : ∀ x y u v : ℂ, Good x y → Good u v →
      ⟪unitPair W (f x) (f y), unitPair W (f u) (f v)⟫_ℂ = ⟪unitPair W x y, unitPair W u v⟫_ℂ) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      (∀ x y : ℂ, Good x y → T (unitPair W x y) = unitPair W (f x) (f y)) ∧
      ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let X := {p : ℂ × ℂ // Good p.1 p.2}
  let v : X → H := fun p ↦ unitPair W p.val.1 p.val.2
  let w : X → H := fun p ↦ unitPair W (f p.val.1) (f p.val.2)
  have hd : Dense (Submodule.span ℂ (Set.range v) : Set H) := by
    apply (unitPair_dense R).mono
    apply Submodule.span_mono
    rintro _ ⟨x, y, h, rfl⟩
    exact ⟨⟨(x, y), h⟩, rfl⟩
  obtain ⟨T, ht, hv, hi⟩ := extend_gram v w hd fun p q ↦ hg _ _ _ _ p.property q.property
  exact ⟨T, ht, fun x y h ↦ hv ⟨(x, y), h⟩, hi⟩

end StatMech.ThreeState.OS
