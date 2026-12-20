module

public import StatMech.Analysis.EnergySpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Dilation estimates on a closed energy window and its complement

Clip the power function at the threshold. On the window, clipping infinitesimally
below the threshold gives a scalar lower bound. On the orthogonal complement, the
excess over the clipped value vanishes, so the clipped operator gives the norm bound.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem projection_lower {A : H →L[ℂ] H} (ha : A.IsPositive)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (x : H) {c : ℝ}
    (he : A (K.starProjection x) = (c : ℂ) • K.starProjection x) :
    c * ‖K.starProjection x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re := by
  have h := ha.re_inner_nonneg_right (x - K.starProjection x)
  rw [map_sub, inner_sub_right, he, inner_smul_right,
    Submodule.starProjection_inner_eq_zero _ _ (K.starProjection_apply_mem x), mul_zero,
    sub_zero, inner_sub_left, ← ha.inner_left_eq_inner_right (K.starProjection x) x,
    he, inner_smul_left,
    Complex.conj_ofReal, RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul] at h
  have hk : (⟪K.starProjection x, x⟫_ℂ).re = ‖K.starProjection x‖ ^ 2 :=
    K.re_inner_starProjection_eq_normSq x
  rw [hk] at h
  exact sub_nonneg.mp h

variable (T : H →L[ℂ] H) (hp : T.IsPositive) (p : ℝ) (h : 0 < p)

include hp h in
/-- The low energy projection is controlled by the dilation quadratic form. -/
theorem energy_low (b : ℝ) (x : H) :
    Real.exp (-b) ^ p * ‖(energySpace T b).starProjection x‖ ^ 2 ≤
      (⟪x, cfc (fun t : ℝ ↦ t ^ p) T x⟫_ℂ).re := by
  have hpw : Continuous (fun t : ℝ ↦ t ^ p) :=
    continuous_id.rpow_const fun _ ↦ .inr h.le
  have hc : Continuous (fun d : ℝ ↦ Real.exp (-d) ^ p) :=
    (Real.continuous_exp.comp continuous_neg).rpow_const fun _ ↦ .inr h.le
  apply le_of_tendsto ((hc.continuousWithinAt (x := b) (s := Set.Ioi b)).tendsto.mul_const _)
  filter_upwards [self_mem_nhdsWithin] with d hd
  let c := Real.exp (-d) ^ p
  let f := fun t : ℝ ↦ min c (t ^ p)
  have hf : Continuous f := continuous_const.min hpw
  have hfpos : (cfc f T).IsPositive := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    apply cfc_nonneg
    intro t ht
    have ht' := spectrum_nonneg_of_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp) ht
    exact le_min (Real.rpow_pos_of_pos (Real.exp_pos _) p).le (Real.rpow_nonneg ht' _)
  have hle : cfc f T ≤ cfc (fun t : ℝ ↦ t ^ p) T :=
    (cfc_le_iff _ _ _ hf.continuousOn hpw.continuousOn hp.isSelfAdjoint).mpr
      fun _ _ ↦ min_le_right _ _
  have hb := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hb
  refine le_trans (projection_lower hfpos (energySpace T b) x ?_) (sub_nonneg.mp hb)
  have he := (mem_energySpace T).mp ((energySpace T b).starProjection_apply_mem x) d hd
    (fun t ↦ f t - c) (hf.sub continuous_const) fun t ht ↦
      sub_eq_zero.mpr (min_eq_left (Real.rpow_le_rpow (Real.exp_pos _).le ht h.le))
  rw [cfc_sub f (fun _ ↦ c) T hf.continuousOn continuousOn_const, cfc_const _ _ hp.isSelfAdjoint,
    sub_apply, sub_eq_zero, Algebra.algebraMap_eq_smul_one,
    smul_apply, one_apply_eq_self,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at he
  exact he

include hp h in
/-- Above a cutoff the dilation norm decays at least as fast as its threshold value. -/
theorem energy_tail (b : ℝ) (y : H) (hy : y ∈ (energySpace T b)ᗮ) :
    ‖cfc (fun t : ℝ ↦ t ^ p) T y‖ ≤ Real.exp (-b) ^ p * ‖y‖ := by
  let c := Real.exp (-b) ^ p
  let f := fun t : ℝ ↦ min c (t ^ p)
  let g := fun t : ℝ ↦ t ^ p - f t
  have hpw : Continuous (fun t : ℝ ↦ t ^ p) :=
    continuous_id.rpow_const fun _ ↦ .inr h.le
  have hf : Continuous f := continuous_const.min hpw
  have hg : Continuous g := hpw.sub hf
  have hT := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hrange (x : H) : cfc g T x ∈ energySpace T b := by
    rw [mem_energySpace]
    intro d hd a ha hzero
    have he : cfc (fun t ↦ a t * g t) T = cfc (fun _ : ℝ ↦ 0) T := by
      apply cfc_congr
      intro t ht
      dsimp only
      by_cases hb : Real.exp (-b) ≤ t
      · rw [hzero t ((Real.exp_le_exp.mpr (neg_le_neg hd.le)).trans hb), zero_mul]
      have hle := Real.rpow_le_rpow (spectrum_nonneg_of_nonneg hT ht) (le_of_not_ge hb) h.le
      simp only [g, f, c, min_eq_right hle, sub_self, mul_zero]
    rw [cfc_mul _ _ _ ha.continuousOn hg.continuousOn, cfc_const_zero] at he
    rw [← mul_apply_eq_comp, he, zero_apply]
  have hz : cfc g T y = 0 := by
    apply ext_inner_left ℂ
    intro x
    have hA : (cfc g T).adjoint = cfc g T :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp IsSelfAdjoint.cfc
    have he := (cfc g T).adjoint_inner_right x y
    rw [hA] at he
    rw [he, inner_zero_right]
    exact (Submodule.mem_orthogonal _ _).mp hy _ (hrange x)
  unfold g at hz
  rw [cfc_sub _ f _ hpw.continuousOn hf.continuousOn, sub_apply,
    sub_eq_zero] at hz
  rw [hz]
  apply ContinuousLinearMap.le_of_opNorm_le
  have hc : 0 ≤ c := (Real.rpow_pos_of_pos (Real.exp_pos _) p).le
  apply norm_cfc_le hc
  intro t ht
  rw [Real.norm_of_nonneg (show 0 ≤ f t from
    le_min hc (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hT ht) _))]
  exact min_le_left _ _

end StatMech
