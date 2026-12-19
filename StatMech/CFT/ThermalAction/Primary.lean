module

public import StatMech.CFT.ThermalAction.Mixed
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transformation of the thermal scalar

Compact-uniform fusion handles the moving shape formed by a disk map.
The finite-difference quotient converges to its derivative, giving the
primary factor of the thermal field from that of the two spins.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.RadialGap.Spectrum.DiskAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Spectrum H} (A : S.DiskAction) {W : ℂ → ℂ → H}
  (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
  (hc : ContinuousOn (fun z : ℂ × ℂ ↦ W z.1 z.2) {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2})
  (ht : ∀ (p : ℂ) (s : ℝ), 0 < s → ‖p‖ + s < 1 → ∀ v, ‖A.T p s v‖ ≤ ‖v‖)

/-- Spin-pair covariance in the distance-ratio form valid for Möbius maps. -/
def CovariantPair (W : ℂ → ℂ → H) (K : H →L[ℂ] H) (f : ℂ → ℂ) : Prop :=
  ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → K (W x y) =
    (↑((‖f x - f y‖ / ‖x-y‖) ^ (4/15 : ℝ) : ℝ) : ℂ) • W (f x) (f y)

include h rot hw hc ht

/-- A nondegenerate limiting shape is enough. There is no uniformity
assumption on the error of a difference quotient. -/
theorem fusion_moving {p b : ℂ} (hp : ‖p‖ < 1) (hb : b ≠ 0) {g : ℝ → ℂ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t : ℝ ↦ (↑(t ^ (-8/15 : ℝ) : ℝ) : ℂ) • W (p + t * g t) p)
      (𝓝[>] 0) (𝓝 ((↑(‖b‖ ^ (8/15 : ℝ) : ℝ) : ℂ) •
        A.center p (S.P (4/5) (W (1/2) (-(1/2)))))) := by
  let shape : ℂ → ℂ × ℂ × ℂ := fun z ↦ (p, z, 0)
  let B := Metric.closedBall b (‖b‖ / 2)
  have hpos := norm_pos_iff.mpr hb
  have hk : IsCompact (shape '' B) :=
    (isCompact_closedBall _ _).image (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hd : ∀ z ∈ shape '' B, ‖z.1‖ < 1 ∧ z.2.1 ≠ z.2.2 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hp, ?_⟩
    change z ≠ 0
    rintro rfl
    have hbad := Metric.mem_closedBall.mp hz
    rw [dist_zero_left] at hbad
    linarith
  have hlim := A.scalar_fusion_compact h rot hw hc ht hk hd
  let v := A.center p (S.P (4/5) (W (1/2) (-(1/2))))
  have hv := ((Complex.continuous_ofReal.tendsto _).comp
    (hg.norm.rpow_const (p := 8/15) (.inl hpos.ne'))).smul_const v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ he,
    hg.eventually (Metric.closedBall_mem_nhds _ (half_pos hpos)), Metric.tendsto_nhds.mp hv _ he]
    with t h' hB hv'
  have hm := h' _ (Set.mem_image_of_mem shape hB)
  simp only [shape, sub_zero, mul_zero, add_zero] at hm
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (by rw [dist_comm]; exact hm) hv').trans_eq (add_halves ε))

/-- The thermal field transforms with dimension 4/5. The only derivative
required is at the insertion point. -/
theorem primary {v : H} {a : ℝ} (ha : 0 < a)
    (hv : S.P (4/5) (W (1/2) (-(1/2))) = (a : ℂ) • v)
    {K : H →L[ℂ] H} {f : ℂ → ℂ} (hk : CovariantPair W K f)
    {p b : ℂ} (hp : ‖p‖ < 1) (hq : ‖f p‖ < 1) (hb : b ≠ 0) (hf : HasDerivAt f b p) :
    K (A.center p v) = (↑(‖b‖ ^ (4/5 : ℝ) : ℝ) : ℂ) • A.center (f p) v := by
  let g := fun t : ℝ ↦ (t : ℂ)⁻¹ • (f (p+t) - f p)
  have hf' : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht')
  have hg : Tendsto g (𝓝[>] 0) (𝓝 b) := (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp hf'
  have hsrc := (K.continuous.tendsto _).comp
    (A.fusion_moving h rot hw hc ht hp (one_ne_zero : (1 : ℂ) ≠ 0) tendsto_const_nhds)
  have hdst := ((Complex.continuous_ofReal.tendsto _).comp
    (hg.norm.rpow_const (p := 4/15) (.inl (norm_ne_zero_iff.mpr hb)))).smul
    (A.fusion_moving h rot hw hc ht hq hb hg)
  have he := tendsto_nhds_unique_of_eventuallyEq hsrc hdst
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖p+(t : ℂ)‖ < 1 := by
    have hsum : Tendsto (fun t : ℝ ↦ p + (t : ℂ)) (𝓝[>] 0) (𝓝 p) := by
      simpa using (tendsto_nhdsWithin_iff.mp hf').1.const_add p
    exact hsum.norm.eventually (gt_mem_nhds hp)
  have heq := he (by
    filter_upwards [hsmall, self_mem_nhdsWithin] with t hpt ht'
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht')
    have hnorm : ‖g t‖ = ‖f (p+t) - f p‖ / ‖p + t - p‖ := by
      rw [add_sub_cancel_left, div_eq_inv_mul]
      simp only [g, norm_smul, norm_inv]
    have hmap : f p + t * g t = f (p+t) := by
      dsimp only [g, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hn, add_sub_cancel]
    simp only [Function.comp_apply, mul_one]
    rw [map_smul, hk _ _ hpt hp (by simpa using hn), hnorm, hmap, smul_comm])
  rw [norm_one, Real.one_rpow, Complex.ofReal_one, one_smul, hv, A.center_smul, A.center_smul,
    map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hb),
    show (4/15 : ℝ) + 8/15 = 4/5 by norm_num, smul_comm _ (a : ℂ)] at heq
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr ha.ne') heq

variable {v : H} {a : ℝ} (ha : 0 < a)
  (hv : S.P (4/5) (W (1/2) (-(1/2))) = (a : ℂ) • v)

include ha hv

/-- Thermal covariance under each affine chart. -/
theorem affine_primary {m b p : ℂ} (hb : b ≠ 0) (hmb : ‖m‖ + ‖b‖ < 1) (hp : ‖p‖ < 1) :
    A.T m b (A.center p v) = (↑(‖b‖ ^ (4/5 : ℝ) : ℝ) : ℂ) • A.center (m+b*p) v := by
  refine A.primary h rot hw hc ht ha hv (f := fun z ↦ m+b*z) ?_ hp ?_ hb ?_
  · intro x y hx hy hxy
    have hdist : ‖m+b*x-(m+b*y)‖ / ‖x-y‖ = ‖b‖ := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, mul_div_cancel_right₀ _
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
    rw [hw m b hb hmb x y hx hy hxy, hdist]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul]
    exact (add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) hp.le) _).trans_lt hmb
  · simpa using (((hasDerivAt_id' p).const_mul b).const_add m)

/-- The denominator squared is the derivative factor of a chart fixing zero. -/
theorem fixing_primary (hg : A.FixPairLaw W) {b c p : ℂ} (hb : b ≠ 0)
    (hcb : ‖c‖ + ‖b‖ < 1) (hp : ‖p‖ < 1) :
    A.G b c (A.center p v) =
      (↑(‖b / (1-c*p)^2‖ ^ (4/5 : ℝ) : ℝ) : ℂ) • A.center (fixMap b c p) v := by
  have hc' := (le_add_of_nonneg_right (norm_nonneg b)).trans_lt hcb
  have hn : 1 - c*p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hlt : ‖c*p‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hp.le).trans_lt hc'
    simp [← he] at hlt
  refine A.primary h rot hw hc ht ha hv (f := fixMap b c) ?_ hp (fixMap_disk hcb hp)
    (div_ne_zero hb (pow_ne_zero _ hn)) ?_
  · intro x y hx hy hxy
    rw [hg b c hb hcb x y hx hy hxy, fixMap_dist hc' hx hy,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  · have hs := ((hasDerivAt_id' p).const_mul b).div
      (((hasDerivAt_id' p).const_mul c).const_sub 1) hn
    simp only [mul_one, show b * (1-c*p) - b*p*(-c) = b by ring] at hs
    exact hs

end StatMech.RadialGap.Spectrum.DiskAction
