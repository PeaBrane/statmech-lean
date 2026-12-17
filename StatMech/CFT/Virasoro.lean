module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Virasoro modes on a common invariant complex vector space. The level-two calculations
are algebraic. Adjointness on an inner product space then gives the thermal null vector. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace StatMech

/-- An algebraic representation of the Virasoro algebra at central charge `c`.
The carrier can be an invariant domain of unbounded Hilbert space operators. -/
structure Virasoro (H : Type*) [AddCommGroup H] [Module ℂ H] (c : ℂ) where
  mode : ℤ → Module.End ℂ H
  comm : ∀ m n v, mode m (mode n v) =
    mode n (mode m v) + ((m : ℂ) - n) • mode (m + n) v +
      if m + n = 0 then (((m : ℂ) ^ 3 - m) * c / 12) • v else 0

namespace Virasoro

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {c h : ℂ}

/-- The zero vector is allowed, so the same predicate applies to null descendants. -/
structure HighestWeight (R : Virasoro H c) (h : ℂ) (v : H) : Prop where
  energy : R.mode 0 v = h • v
  positive : ∀ n, 0 < n → R.mode n v = 0

variable {R : Virasoro H c} {v : H}

/-- Applying mode `n` changes the energy by `-n`. -/
theorem energy_shift (he : R.mode 0 v = h • v) (n : ℤ) :
    R.mode 0 (R.mode n v) = (h - n) • R.mode n v := by
  rw [R.comm, he, map_smul]
  simp
  module

private theorem annihilate {m n : ℤ} (hm : R.mode m v = 0) (hs : R.mode (m + n) v = 0)
    (hne : m + n ≠ 0) : R.mode m (R.mode n v) = 0 := by
  rw [R.comm, hm, hs, ite_eq_right hne]
  simp

namespace HighestWeight

variable (hv : R.HighestWeight h v)
include hv

theorem mode_one_one : R.mode 1 (R.mode (-1) v) = (2 * h) • v := by
  rw [R.comm, hv.positive 1 (by decide)]
  norm_num [hv.energy]
  module

theorem mode_one_two : R.mode 1 (R.mode (-2) v) = (3 : ℂ) • R.mode (-1) v := by
  rw [R.comm, hv.positive 1 (by decide)]
  norm_num

theorem mode_two_two : R.mode 2 (R.mode (-2) v) = (4 * h + c / 2) • v := by
  rw [R.comm, hv.positive 2 (by decide)]
  norm_num [hv.energy]
  module

theorem mode_one_sq :
    R.mode 1 (R.mode (-1) (R.mode (-1) v)) = (4 * h + 2) • R.mode (-1) v := by
  rw [R.comm, hv.mode_one_one, map_smul]
  norm_num [energy_shift hv.energy]
  module

theorem mode_two_sq : R.mode 2 (R.mode (-1) (R.mode (-1) v)) = (6 * h) • v := by
  have h₂ : R.mode 2 (R.mode (-1) v) = 0 :=
    annihilate (hv.positive _ (by decide)) (hv.positive _ (by decide)) (by decide)
  rw [R.comm, h₂]
  norm_num [hv.mode_one_one]
  module

theorem mode_one_sq_two :
    R.mode 1 (R.mode 1 (R.mode (-2) v)) = (6 * h) • v := by
  rw [hv.mode_one_two, map_smul, hv.mode_one_one]
  module

theorem mode_one_sq_sq :
    R.mode 1 (R.mode 1 (R.mode (-1) (R.mode (-1) v))) = (4 * h * (2 * h + 1)) • v := by
  rw [hv.mode_one_sq, map_smul, hv.mode_one_one]
  module

end HighestWeight

/-- Level-two descendant of the thermal primary in the three-state theory. -/
def thermalVector (R : Virasoro H c) (v : H) : H :=
  R.mode (-2) v - (5 / 6 : ℂ) • R.mode (-1) (R.mode (-1) v)

theorem thermal_energy (hv : R.HighestWeight (2 / 5) v) :
    R.mode 0 (R.thermalVector v) = (12 / 5 : ℂ) • R.thermalVector v := by
  rw [thermalVector, map_sub, map_smul, energy_shift hv.energy,
    energy_shift (energy_shift hv.energy (-1))]
  norm_num
  module

theorem thermal_one (hv : R.HighestWeight (2 / 5) v) :
    R.mode 1 (R.thermalVector v) = 0 := by
  rw [thermalVector, map_sub, map_smul, hv.mode_one_two, hv.mode_one_sq]
  module

theorem thermal_two (hv : R.HighestWeight (2 / 5) v) :
    R.mode 2 (R.thermalVector v) = ((c - 4 / 5) / 2) • v := by
  rw [thermalVector, map_sub, map_smul, hv.mode_two_two, hv.mode_two_sq]
  module

theorem thermal_higher (hv : R.HighestWeight (2 / 5) v) {n : ℤ} (hn : 2 < n) :
    R.mode n (R.thermalVector v) = 0 := by
  have hk (m : ℤ) (hm : 1 < m) : R.mode m (R.mode (-1) v) = 0 :=
    annihilate (hv.positive _ (by omega)) (hv.positive _ (by omega)) (by omega)
  have ht : R.mode n (R.mode (-2) v) = 0 :=
    annihilate (hv.positive _ (by omega)) (hv.positive _ (by omega)) (by omega)
  have hs : R.mode n (R.mode (-1) (R.mode (-1) v)) = 0 :=
    annihilate (hk _ (by omega)) (hk _ (by omega)) (by omega)
  rw [thermalVector, map_sub, map_smul, ht, hs, smul_zero, sub_zero]

/-- At central charge 4/5 the thermal descendant is singular without using positivity. -/
theorem thermal_singular {T : Virasoro H (4 / 5)} (hv : T.HighestWeight (2 / 5) v) :
    T.HighestWeight (12 / 5) (T.thermalVector v) := by
  refine ⟨thermal_energy hv, fun n hn ↦ ?_⟩
  rcases (show n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | h
  · exact thermal_one hv
  · rw [thermal_two hv, sub_self, zero_div, zero_smul]
  · exact thermal_higher hv h

section Inner

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Adjointness on the invariant domain, with no completeness or boundedness requirement. -/
def IsUnitary (T : Virasoro K c) : Prop :=
  ∀ n v w, ⟪T.mode n v, w⟫_ℂ = ⟪v, T.mode (-n) w⟫_ℂ

variable {T : Virasoro K c} {u : K}

theorem level_one_gram (hu : T.IsUnitary) (hv : T.HighestWeight h u) :
    ⟪T.mode (-1) u, T.mode (-1) u⟫_ℂ = (2 * h) * ⟪u, u⟫_ℂ := by
  rw [hu, neg_neg, hv.mode_one_one, inner_smul_right]

/-- Gram entries in the ordered pair of descendants `L₋₂ u`, `L₋₁ L₋₁ u`. -/
theorem level_two_gram (hu : T.IsUnitary) (hv : T.HighestWeight h u) :
    let a := T.mode (-2) u
    let b := T.mode (-1) (T.mode (-1) u)
    ⟪a, a⟫_ℂ = (4 * h + c / 2) * ⟪u, u⟫_ℂ ∧
    ⟪a, b⟫_ℂ = (6 * h) * ⟪u, u⟫_ℂ ∧
    ⟪b, a⟫_ℂ = (6 * h) * ⟪u, u⟫_ℂ ∧
    ⟪b, b⟫_ℂ = (4 * h * (2 * h + 1)) * ⟪u, u⟫_ℂ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu, neg_neg, hv.mode_two_two, inner_smul_right]
  · rw [hu, neg_neg, hv.mode_two_sq, inner_smul_right]
  · rw [hu, neg_neg, hu, neg_neg, hv.mode_one_sq_two, inner_smul_right]
  · rw [hu, neg_neg, hu, neg_neg, hv.mode_one_sq_sq, inner_smul_right]

/-- The thermal norm identity before fixing the central charge or normalizing the state. -/
theorem thermal_inner (hu : T.IsUnitary) (hv : T.HighestWeight (2 / 5) u) :
    ⟪T.thermalVector u, T.thermalVector u⟫_ℂ = ((c - 4 / 5) / 2) * ⟪u, u⟫_ℂ := by
  conv_lhs =>
    lhs
    unfold thermalVector
  rw [inner_sub_left, inner_smul_left, hu, neg_neg, hu, neg_neg, thermal_two hv,
    thermal_one hv, inner_zero_right, mul_zero, sub_zero, inner_smul_right]

theorem thermal_norm_sq {r : ℝ} {S : Virasoro K r}
    (hu : S.IsUnitary) (hv : S.HighestWeight (2 / 5) u) :
    ‖S.thermalVector u‖ ^ 2 = ((r - 4 / 5) / 2) * ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_ofNat] using thermal_inner hu hv

/-- A nonzero thermal primary forces central charge at least 4/5. -/
theorem thermal_charge_bound {r : ℝ} {S : Virasoro K r}
    (hu : S.IsUnitary) (hv : S.HighestWeight (2 / 5) u) (hne : u ≠ 0) :
    4 / 5 ≤ r := by
  have hpos := sq_nonneg ‖S.thermalVector u‖
  rw [thermal_norm_sq hu hv] at hpos
  have hdiv := nonneg_of_mul_nonneg_left hpos (pow_pos (norm_pos_iff.mpr hne) 2)
  apply sub_nonneg.mp
  simpa only [zero_mul] using (le_div_iff₀ two_pos).mp hdiv

/-- The singular vector vanishes in a positive inner product space. -/
theorem thermal_null {S : Virasoro K (4 / 5)} (hu : S.IsUnitary)
    (hv : S.HighestWeight (2 / 5) u) : S.thermalVector u = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [thermal_inner hu hv, sub_self, zero_div, zero_mul]

/-- The level-two identity in the form used by a Ward operator. -/
theorem thermal_relation {S : Virasoro K (4 / 5)} (hu : S.IsUnitary)
    (hv : S.HighestWeight (2 / 5) u) :
    S.mode (-2) u = (5 / 6 : ℂ) • S.mode (-1) (S.mode (-1) u) :=
  sub_eq_zero.mp (thermal_null hu hv)

end Inner
end Virasoro
end StatMech
