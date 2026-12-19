module

public import StatMech.CFT.RadialGap
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The action on the thermal floor

For the disk action in §3, the spectral lower bound and continuity at linear
maps give the action of maps fixing zero on the bottom eigenspace. Adjointness
then gives the projected affine law of centered pairs in the scalar sector.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace StatMech.RadialGap.Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Disk action data on the reducing pair space. The parameters of `T p b`
give the map `z ↦ p + b*z`, those of `G b c` the map `z ↦ b*z/(1-c*z)`.
Only strict disk contractions enter the composition and reflection laws. -/
structure DiskAction (S : Spectrum H) where
  T : ℂ → ℂ → H →L[ℂ] H
  G : ℂ → ℂ → H →L[ℂ] H
  R : ℝ → H →L[ℂ] H
  dilate_symm : ∀ r, 0 < r → r < 1 → ∀ x y, ⟪x, S.D r y⟫_ℂ = ⟪S.D r x, y⟫_ℂ
  adj : ∀ p b, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ∀ x y, ⟪x, T p b y⟫_ℂ = ⟪G (conj b) (conj p) x, y⟫_ℂ
  affine_dilate : ∀ p b, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ∀ r, 0 < r → r < 1 →
    ∀ x, T p b (S.D r x) = T p (b * r) x
  fix_dilate : ∀ b c, b ≠ 0 → ‖c‖ + ‖b‖ < 1 → ∀ r, 0 < r → r < 1 →
    ∀ x, G b c (S.D r x) = S.D r (G b (r * c) x)
  linear : ∀ b, b ≠ 0 → ‖b‖ < 1 → ∀ x, G b 0 x = R b.arg (S.D ‖b‖ x)
  strong : ∀ b, b ≠ 0 → ‖b‖ < 1 → ∀ x, ContinuousAt (fun c ↦ G b c x) 0

namespace DiskAction

variable {S : Spectrum H} (A : S.DiskAction)

/-- Rotation acts trivially on the thermal eigenspace. -/
def Scalar : Prop := ∀ θ v, A.R θ (S.P (4/5) v) = S.P (4/5) v

/-- Affine covariance before projection, with two point-spin factors. -/
def PairLaw (W : ℂ → ℂ → H) : Prop :=
  ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
    A.T p b (W x y) = (↑(‖b‖ ^ (4/15 : ℝ) : ℝ) : ℂ) • W (p+b*x) (p+b*y)

private theorem small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
  Filter.Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))

variable {a : ℝ}

include A in
/-- Self-adjointness of the bottom projection follows by the strong dilation limit. -/
theorem project_symm (h : ∀ v, S.Above a v) (x y : H) :
    ⟪x, S.P a y⟫_ℂ = ⟪S.P a x, y⟫_ℂ := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner (S.strong h y))
    ((S.strong h x).inner tendsto_const_nhds) ?_
  filter_upwards [small] with r hr
  simp only [scaled, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    A.dilate_symm r hr.1 hr.2]

/-- Intertwining of the two dilations makes the rescaled action constant. -/
theorem intertwine (h : ∀ v, S.Above a v) (b c : ℂ) (hb : b ≠ 0) (hcb : ‖c‖ + ‖b‖ < 1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) (x : H) :
    S.scaled a r (A.G b (r * c) (S.P a x)) = A.G b c (S.P a x) := by
  rw [scaled, smul_apply, ← A.fix_dilate b c hb hcb r hr hr', S.atom a x (h x) r hr hr',
    map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_smul]

/-- Contraction of the rescaled dilation suppresses the nonlinear part at the floor. -/
theorem fix_zero (h : ∀ v, S.Above a v) (b c : ℂ) (hb : b ≠ 0) (hcb : ‖c‖ + ‖b‖ < 1)
    (x : H) : A.G b c (S.P a x) = (↑(‖b‖ ^ a : ℝ) : ℂ) • A.R b.arg (S.P a x) := by
  have hb' : ‖b‖ < 1 := by linarith [norm_nonneg c]
  have hc : Tendsto (fun r : ℝ ↦ (r : ℂ) * c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt.tendsto.mul_const c :
      Tendsto (fun r : ℝ ↦ (r : ℂ) * c) (𝓝[>] 0) (𝓝 ((↑(0 : ℝ) : ℂ) * c)))
  have ht : Tendsto (fun r : ℝ ↦ A.G b (r * c) (S.P a x)) (𝓝[>] 0) (𝓝 (A.G b 0 (S.P a x))) :=
    (A.strong b hb hb' (S.P a x)).tendsto.comp hc
  have he : A.G b c (S.P a x) = A.G b 0 (S.P a x) := by
    apply eq_of_dist_eq_zero
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_iff_dist_tendsto_zero.mp ht) ?_) dist_nonneg
    filter_upwards [small] with r hr
    change dist _ _ ≤ dist (A.G b (r * c) (S.P a x)) _
    have hm := S.scaled_le (h (A.G b (r * c) (S.P a x) - A.G b 0 (S.P a x))) hr.1 hr.2 a
    rw [map_sub, A.intertwine h b c hb hcb r hr.1 hr.2 x, sub_self, Real.rpow_zero, one_mul] at hm
    have hz := A.intertwine h b 0 hb (by simpa using hb') r hr.1 hr.2 x
    rw [mul_zero] at hz
    rw [hz] at hm
    simpa only [dist_eq_norm] using hm
  rw [he, A.linear b hb hb', S.atom a x (h x) _ (norm_pos_iff.mpr hb) hb', map_smul]

/-- On a scalar floor the affine map contributes exactly its length scale. -/
theorem project_affine (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar)
    (p b : ℂ) (hb : b ≠ 0) (hpb : ‖p‖ + ‖b‖ < 1) (x : H) :
    S.P (4/5) (A.T p b x) = (↑(‖b‖ ^ (4/5 : ℝ) : ℝ) : ℂ) • S.P (4/5) x := by
  apply ext_inner_left ℂ
  intro y
  rw [A.project_symm h, A.adj p b hb hpb,
    A.fix_zero h (conj b) (conj p) (by simpa) (by simpa), rot, Complex.norm_conj,
    inner_smul_left, Complex.conj_ofReal, inner_smul_right, A.project_symm h]

/-- The centered pair has residual homogeneity 4/5 − 4/15 = 8/15. -/
theorem project_pair (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar)
    (W : ℂ → ℂ → H) (hw : A.PairLaw W) (p b : ℂ) (hb : b ≠ 0) (hpb : ‖p‖ + ‖b‖ < 1)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    S.P (4/5) (W (p+b*x) (p+b*y)) = (↑(‖b‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • S.P (4/5) (W x y) := by
  have ht := A.project_affine h rot p b hb hpb (W x y)
  rw [hw p b hb hpb x y hx hy hxy, map_smul] at ht
  have hpos := norm_pos_iff.mpr hb
  apply smul_right_injective H (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos hpos (4/15 : ℝ)).ne')
  dsimp only
  rw [ht, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
  norm_num

end DiskAction
end StatMech.RadialGap.Spectrum
