module

public import StatMech.CFT.Virasoro
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endpoint nulls in the three-state spin fusion graph

Three short null relations eliminate the extra edges left by the spin null polynomial.
Only the six Ward evaluations entering these relations are needed.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace StatMech.Virasoro

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {a c : ℂ} {T : Virasoro H c} {v : H}

/-- The level-three candidate normalized to have leading coefficient one. -/
def levelThreeVector (T : Virasoro H c) (a : ℂ) (v : H) :=
  T.mode (-1) (T.mode (-1) (T.mode (-1) v)) -
    (2 * (a + 1)) • T.mode (-2) (T.mode (-1) v) + (a * (a + 1)) • T.mode (-3) v

theorem levelThree_one (hv : T.HighestWeight a v) :
    T.mode 1 (T.levelThreeVector a v) = 0 := by
  have h₁ := energy_shift hv.energy (-1)
  have h₂ := energy_shift h₁ (-1)
  rw [levelThreeVector, map_add, map_sub, map_smul, map_smul, T.comm 1 (-1),
    T.comm 1 (-2), T.comm 1 (-3)]
  norm_num [hv.mode_one_sq, hv.mode_one_one, hv.positive 1 (by decide), h₂, map_smul]
  module

theorem levelThree_two (hv : T.HighestWeight a v) :
    T.mode 2 (T.levelThreeVector a v) =
      (-3 * a ^ 2 + (7 - c) * a - 2 - c) • T.mode (-1) v := by
  have h₁ := energy_shift hv.energy (-1)
  have h₂ : T.mode 2 (T.mode (-1) v) = 0 := by
    rw [T.comm 2 (-1)]
    norm_num [hv.positive 1 (by decide), hv.positive 2 (by decide)]
  rw [levelThreeVector, map_add, map_sub, map_smul, map_smul, T.comm 2 (-1),
    T.comm 2 (-2), T.comm 2 (-3)]
  norm_num [hv.mode_two_sq, hv.mode_one_sq, hv.positive 2 (by decide), h₁, h₂, map_smul]
  module

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {S : Virasoro K c} {u : K}

theorem vacuum_null (hu : S.IsUnitary) (hv : S.HighestWeight 0 u) : S.mode (-1) u = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [level_one_gram hu hv, mul_zero, zero_mul]

/-- At a root of the level-three equation the vector is orthogonal to every term of
its own expansion. Adjointness and positivity suffice to conclude it vanishes. -/
theorem levelThree_null (hu : S.IsUnitary) (hv : S.HighestWeight a u)
    (he : -3 * a ^ 2 + (7 - c) * a - 2 - c = 0) : S.levelThreeVector a u = 0 := by
  have h₁ := levelThree_one hv
  have h₂ := levelThree_two hv
  rw [he, zero_smul] at h₂
  have h₃ : S.mode 3 (S.levelThreeVector a u) = 0 := by
    have hc := S.comm 1 2 (S.levelThreeVector a u)
    norm_num [h₁, h₂] at hc
    exact hc
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  conv_lhs =>
    lhs
    unfold levelThreeVector
  rw [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, hu, neg_neg, h₁,
    hu (-2), neg_neg, h₂, hu (-3), neg_neg, h₃]
  simp

theorem subleading_thermal_null {R : Virasoro K (4 / 5)} (hu : R.IsUnitary)
    (hv : R.HighestWeight (7 / 5) u) : R.levelThreeVector (7 / 5) u = 0 :=
  levelThree_null hu hv (by norm_num)

theorem parafermion_null {R : Virasoro K (4 / 5)} (hu : R.IsUnitary)
    (hv : R.HighestWeight (2 / 3) u) : R.levelThreeVector (2 / 3) u = 0 :=
  levelThree_null hu hv (by norm_num)

/-- The thermal null in the leading coefficient convention used for the graph. -/
theorem thermal_null_monic {R : Virasoro K (4 / 5)} (hu : R.IsUnitary)
    (hv : R.HighestWeight (2 / 5) u) :
    R.mode (-1) (R.mode (-1) u) - (6 / 5 : ℂ) • R.mode (-2) u = 0 := by
  rw [thermal_relation hu hv]
  module

end StatMech.Virasoro

namespace StatMech.ThreeState

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Ward prefix rule on powers of the translation mode, through total level three.
The opposite endpoint is primary and the inserted spin has weight 1/15. -/
def EndpointWard (T : Virasoro K (4 / 5)) (v : K) (F : K →ₗ[ℂ] ℂ) (a b : ℂ) : Prop :=
  ∀ k ℓ : ℕ, 0 < k → k + ℓ ≤ 3 →
    F (T.mode (-(k : ℤ)) ((T.mode (-1) ^ ℓ) v)) =
      (a + 1 / 15 - b + ℓ + (k - 1 : ℂ) * (1 / 15)) * F ((T.mode (-1) ^ ℓ) v)

/-- A necessary local test for a nonzero reduced coupling at the indicated endpoint.
The coefficient is an algebraic linear functional on the invariant domain. -/
def EndpointCheck (a b : ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (T : Virasoro H (4 / 5)) (v : H) (F : H →ₗ[ℂ] ℂ),
    T.IsUnitary ∧ T.HighestWeight a v ∧ F v ≠ 0 ∧ EndpointWard T v F a b

namespace EndpointWard

variable {T : Virasoro K (4 / 5)} {v : K} {F : K →ₗ[ℂ] ℂ} {a b : ℂ}

theorem primary_mode (h : EndpointWard T v F a b) {k : ℕ} (hk : 0 < k) (hu : k ≤ 3) :
    F (T.mode (-(k : ℤ)) v) = (a + k * (1 / 15) - b) * F v := by
  simpa only [pow_zero, one_apply_eq_self, Nat.cast_zero, add_zero,
    show a + 1 / 15 - b + (k - 1 : ℂ) * (1 / 15) = a + k * (1 / 15) - b by ring]
    using h k 0 hk hu

theorem translation (h : EndpointWard T v F a b) :
    F (T.mode (-1) v) = (a + 1 / 15 - b) * F v := by
  simpa using h.primary_mode (k := 1) (by decide) (by decide)

theorem square (h : EndpointWard T v F a b) :
    F (T.mode (-1) (T.mode (-1) v)) = (a + 1 / 15 - b + 1) * F (T.mode (-1) v) := by
  simpa using h 1 1 (by decide) (by decide)

theorem cube (h : EndpointWard T v F a b) :
    F (T.mode (-1) (T.mode (-1) (T.mode (-1) v))) =
      (a + 1 / 15 - b + 2) * F (T.mode (-1) (T.mode (-1) v)) := by
  simpa [pow_two, mul_apply_eq_comp] using h 1 2 (by decide) (by decide)

theorem mixed (h : EndpointWard T v F a b) :
    F (T.mode (-2) (T.mode (-1) v)) =
      (a + 1 / 15 - b + 1 + 1 / 15) * F (T.mode (-1) v) := by
  simpa [show (2 : ℂ) - 1 = 1 by norm_num] using h 2 1 (by decide) (by decide)

theorem multiplier_one (h : EndpointWard T v F 0 (2 / 5)) :
    F (T.mode (-1) v) = (-1 / 3) * F v := by
  rw [h.translation]
  ring

theorem multiplier_seven (h : EndpointWard T v F (2 / 5) (7 / 5)) :
    F (T.mode (-1) (T.mode (-1) v) - (6 / 5 : ℂ) • T.mode (-2) v) =
      (44 / 45) * F v := by
  have h₂ := h.primary_mode (k := 2) (by decide) (by decide)
  push_cast at h₂
  rw [map_sub, map_smul, smul_eq_mul, h.square, h.translation, h₂]
  ring

theorem multiplier_thirteen (h : EndpointWard T v F (7 / 5) 3) :
    F (T.levelThreeVector (7 / 5) v) = (-5236 / 675) * F v := by
  have h₃ := h.primary_mode (k := 3) (by decide) (by decide)
  push_cast at h₃
  rw [Virasoro.levelThreeVector, map_add, map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, h.cube, h.mixed, h.square, h.translation, h₃]
  ring

theorem vanish_one (hw : EndpointWard T v F 0 (2 / 5))
    (hu : T.IsUnitary) (hv : T.HighestWeight 0 v) : F v = 0 := by
  have h := hw.multiplier_one
  rw [Virasoro.vacuum_null hu hv, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem vanish_seven (hw : EndpointWard T v F (2 / 5) (7 / 5))
    (hu : T.IsUnitary) (hv : T.HighestWeight (2 / 5) v) : F v = 0 := by
  have h := hw.multiplier_seven
  rw [Virasoro.thermal_null_monic hu hv, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem vanish_thirteen (hw : EndpointWard T v F (7 / 5) 3)
    (hu : T.IsUnitary) (hv : T.HighestWeight (7 / 5) v) : F v = 0 := by
  have h := hw.multiplier_thirteen
  rw [Virasoro.subleading_thermal_null hu hv, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end EndpointWard

theorem no_edge_one : ¬ EndpointCheck 0 (2 / 5) := by
  rintro ⟨H, _, _, T, v, F, hu, hv, hn, hw⟩
  exact hn (hw.vanish_one hu hv)

theorem no_edge_seven : ¬ EndpointCheck (2 / 5) (7 / 5) := by
  rintro ⟨H, _, _, T, v, F, hu, hv, hn, hw⟩
  exact hn (hw.vanish_seven hu hv)

theorem no_edge_thirteen : ¬ EndpointCheck (7 / 5) 3 := by
  rintro ⟨H, _, _, T, v, F, hu, hv, hn, hw⟩
  exact hn (hw.vanish_thirteen hu hv)

end StatMech.ThreeState
