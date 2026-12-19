module

public import StatMech.CFT.ThermalAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# The single thermal line of a centered pair

Revised three-state paper, §3, equations `rad:scalarproj` and `rad:scalarfusion`.
A pair and the reflected witness can be contracted to the same ordered segment.
This fixes the vector, including its phase, from the affine transformation law.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace StatMech.RadialGap.Spectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For any real homogeneity exponent, a single ordered unit segment determines
the values on all distinct pairs in the open disk. -/
theorem pair_of_affine {k : ℝ} (U : ℂ → ℂ → H)
    (ha : ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      U (p + b * x) (p + b * y) = (↑(‖b‖ ^ k : ℝ) : ℂ) • U x y)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    U x y = (↑(‖x - y‖ ^ k : ℝ) : ℂ) • U (1/2) (-(1/2)) := by
  let b : ℂ := 1/8
  let c := b * (x - y)
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hxy)
  have hbn : ‖b‖ = (1/8 : ℝ) := by norm_num [b, norm_div]
  have hcn : ‖c‖ < (1/4 : ℝ) := by
    rw [show c = b * (x - y) from rfl, norm_mul, hbn]
    linarith [norm_sub_le x y]
  have hu : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]
  have h₁ := ha (-(b * x)) b hb (by rw [norm_neg, norm_mul, hbn]; linarith) x y hx hy hxy
  have h₂ := ha (-(c * (1/2))) c hc (by rw [norm_neg, norm_mul, hu]; linarith)
    (1/2) (-(1/2)) (by rw [hu]; norm_num) (by rw [norm_neg, hu]; norm_num) (by norm_num)
  rw [neg_add_cancel] at h₁ h₂
  rw [show -(c * (1/2)) + c * -(1/2) = -(b * x) + b * y by unfold c; ring] at h₂
  rw [show c = b * (x - y) from rfl, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Complex.ofReal_mul, mul_smul] at h₂
  exact smul_right_injective H
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) k).ne')
    (h₁.symm.trans h₂)

/-- On a dense pair span, the range of a continuous operator with the affine
pair law is the span of the witness image. -/
theorem pair_range {k : ℝ} (E : H →L[ℂ] H) (W : ℂ → ℂ → H)
    (hd : Dense (Submodule.span ℂ {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧
      x ≠ y ∧ W x y = w} : Set H))
    (ha : ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      E (W (p + b * x) (p + b * y)) = (↑(‖b‖ ^ k : ℝ) : ℂ) • E (W x y)) :
    LinearMap.range E.toLinearMap = Submodule.span ℂ {E (W (1/2) (-(1/2)))} := by
  let L := Submodule.span ℂ {E (W (1/2) (-(1/2)))}
  have h : Submodule.span ℂ {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧ W x y = w}
      ≤ L.comap E.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_,
      (pair_of_affine (fun x y ↦ E (W x y)) ha hx hy hxy).symm⟩
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_, rfl⟩)
  rintro _ ⟨v, rfl⟩
  have h' : IsClosed (L.comap E.toLinearMap : Set H) :=
    L.isClosed_of_finiteDimensional.preimage E.continuous
  exact closure_minimal (show _ ⊆ (L.comap E.toLinearMap : Set H) from h) h' (hd v)

variable (S : Spectrum H)

/-- Strong convergence of the scaled dilations is uniform on compact families of vectors. -/
theorem strong_compact {a : ℝ} (ha : ∀ v, S.Above a v) {K : Set H} (hK : IsCompact K) :
    TendstoUniformlyOn (fun r ↦ S.scaled a r) (S.P a) (𝓝[>] 0) K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x _
  have hε : 0 < ε / 3 := by linarith
  have hP := Metric.tendsto_nhds.mp ((S.P a).continuous.continuousWithinAt
    (x := x) (s := K)).tendsto (ε/3) hε
  refine ⟨{y | dist (S.P a y) (S.P a x) < ε / 3 ∧ dist y x < ε / 3},
    hP.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)), ?_⟩
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [Metric.tendsto_nhds.mp (S.strong ha x) _ hε, hs,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr h0 h1
  rintro y ⟨hy, hy'⟩
  have hd : dist (S.scaled a r x) (S.scaled a r y) ≤ dist y x := by
    rw [dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
    simpa using S.scaled_le (ha (y - x)) h0 h1 a
  exact (dist_triangle _ (S.P a x) _).trans_lt (by
    rw [dist_comm _ (S.P a x)] at hr
    linarith [dist_triangle (S.P a x) (S.scaled a r x) (S.scaled a r y)])

theorem fixed_of_normalized
    {S : Spectrum H} {a c : ℝ} {w ε : H} (hc : 0 < c) (hw : S.P a w = (c : ℂ) • ε) :
    S.P a ε = ε := by
  apply smul_right_injective H (Complex.ofReal_ne_zero.mpr hc.ne')
  dsimp only
  rw [← map_smul, ← hw, S.nested _ _ le_rfl]

namespace Thermal

/-- The same contraction on a centered pair can be written as dilation at the
origin followed by a fixed affine map. -/
private theorem factors {t u s : ℝ} (ht : 0 < t) (hu : 0 < u) (hs : 0 < s) :
    (s ^ (-(4 / 5 : ℝ)) * u ^ (-(8 / 15 : ℝ))) *
      ((t / (s * u)) ^ (-(4 / 5 : ℝ)) * (s * (t / (s * u))) ^ (4 / 15 : ℝ)) =
      t ^ (-8 / 15 : ℝ) := by
  let r := t / (s * u)
  have hr : 0 < r := div_pos ht (mul_pos hs hu)
  change _ * (r ^ _ * (s * r) ^ _) = _
  rw [Real.mul_rpow hs.le hr.le]
  rw [show (-8 / 15 : ℝ) = -(8 / 15 : ℝ) by ring]
  calc
    _ = (s ^ (-(4 / 5 : ℝ)) * s ^ (4 / 15 : ℝ)) *
        (r ^ (-(4 / 5 : ℝ)) * r ^ (4 / 15 : ℝ)) * u ^ (-(8 / 15 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hr, show -(4 / 5 : ℝ) + 4 / 15 = -(8 / 15) by ring,
        ← Real.mul_rpow hs.le hr.le, ← Real.mul_rpow (mul_pos hs hr).le hu.le,
        show s * r * u = t by rw [mul_right_comm, mul_div_cancel₀ t (mul_pos hs hu).ne']]

private theorem rescale {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    Tendsto (fun t : ℝ ↦ t / (s * u)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      |>.div_const (s * u))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos ht (mul_pos hs hu)

private theorem radius (x y : ℂ) :
    ∃ u : ℝ, 0 < u ∧ ‖(u : ℂ) * x‖ < 1 ∧ ‖(u : ℂ) * y‖ < 1 := by
  let u := (1 + ‖x‖ + ‖y‖)⁻¹
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u, hu, ?_, ?_⟩ <;>
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, ← div_eq_inv_mul,
      div_lt_one (by positivity)] <;> linarith [norm_nonneg x, norm_nonneg y]

end Thermal

namespace DiskAction
open Thermal

variable {S : Spectrum H} (A : S.DiskAction) {W : ℂ → ℂ → H}
  {p x y : ℂ} {s u t : ℝ}

theorem project_shape (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    S.P (4/5) (W x y) =
      (↑(‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • S.P (4/5) (W (1/2) (-(1/2))) :=
  pair_of_affine (fun x y ↦ S.P (4/5) (W x y)) (A.project_pair h rot W hw) hx hy hxy

/-- The spectral cutoff at the thermal floor has rank one on the pair space. -/
theorem thermal_rank (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    (hd : Dense (Submodule.span ℂ {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧ W x y = w} : Set H))
    (hn : S.P (4/5) (W (1/2) (-(1/2))) ≠ 0) :
    Module.finrank ℂ (LinearMap.range (S.P (4/5)).toLinearMap) = 1 := by
  rw [pair_range _ _ hd (A.project_pair h rot W hw)]
  exact finrank_span_singleton hn

private def factor (s u : ℝ) : ℂ :=
  ↑(s ^ (-(4 / 5 : ℝ)) * u ^ (-(8 / 15 : ℝ)) : ℝ)

/-- Factor the pair at scale t through a fixed affine map into the desired disk.
Here u is a fixed preliminary contraction of the (possibly large) shape. -/
private theorem factor_pair (hw : A.PairLaw W) (hs : 0 < s) (hp : ‖p‖ + s < 1)
    (hu : 0 < u) (hx : ‖(u : ℂ) * x‖ < 1) (hy : ‖(u : ℂ) * y‖ < 1) (hxy : x ≠ y)
    (ht : 0 < t) (ht' : t / (s * u) < 1) :
    factor s u • A.T p s (S.scaled (4/5) (t / (s * u)) (W (u * x) (u * y))) =
      (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (p + t * x) (p + t * y) := by
  let r := t / (s * u)
  have hr : 0 < r := div_pos ht (mul_pos hs hu)
  have hsr : 0 < s * r := mul_pos hs hr
  have hsr' : ‖p‖ + ‖((s : ℂ) * r)‖ < 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hsr.le]
    linarith [mul_lt_mul_of_pos_left (show r < 1 from ht') hs]
  have hc : (↑s : ℂ) * r * u = t := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm]
    congr 1
    exact mul_div_cancel₀ _ (mul_pos hs hu).ne'
  change factor s u • A.T p s (S.scaled (4/5) r _) = _
  rw [scaled, smul_apply, map_smul, A.affine_dilate _ _ (Complex.ofReal_ne_zero.mpr hs.ne')
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hs.le]) r hr ht',
    hw _ _ (by rw [← Complex.ofReal_mul]; exact Complex.ofReal_ne_zero.mpr hsr.ne') hsr' _ _ hx hy
      (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hu.ne') |>.ne hxy),
    ← mul_assoc ((s : ℂ) * r) (u : ℂ) x, ← mul_assoc ((s : ℂ) * r) (u : ℂ) y, hc,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hsr.le, smul_smul, smul_smul,
    factor, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc _ (r ^ _),
    factors ht hu hs]

private theorem factor_projection (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar)
    (hw : A.PairLaw W) (p : ℂ) (s : ℝ) (hu : 0 < u)
    (hx : ‖(u : ℂ) * x‖ < 1) (hy : ‖(u : ℂ) * y‖ < 1) (hxy : x ≠ y) :
    factor s u • A.T p s (S.P (4/5) (W (u * x) (u * y))) =
      (↑(‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) •
        (↑(s ^ (-(4 / 5 : ℝ)) : ℝ) : ℂ) • A.T p s (S.P (4/5) (W (1/2) (-(1/2)))) := by
  rw [A.project_shape h rot hw hx hy
    (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hu.ne') |>.ne hxy), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hu.le, Real.mul_rpow hu.le (norm_nonneg _), map_smul,
    smul_smul, smul_smul, factor, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_assoc, mul_assoc _ (u ^ (-(8 / 15 : ℝ))), ← Real.rpow_add hu, neg_add_cancel,
    Real.rpow_zero, mul_one, mul_comm]

/-- The norm limit in `rad:scalarfusion` holds for every shape at every disk center.
The witness projection is kept unnormalized so the formula also covers a zero image. -/
theorem scalar_fusion (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    (hs : 0 < s) (hp : ‖p‖ + s < 1) (hxy : x ≠ y) :
    Tendsto (fun t : ℝ ↦ (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (p + t * x) (p + t * y))
      (𝓝[>] 0) (𝓝 ((↑(‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) •
        (↑(s ^ (-(4 / 5 : ℝ)) : ℝ) : ℂ) • A.T p s (S.P (4/5) (W (1/2) (-(1/2)))))) := by
  obtain ⟨u, hu, hx, hy⟩ := radius x y
  rw [← A.factor_projection h rot hw p s hu hx hy hxy]
  have hl := (S.strong h (W (u * x) (u * y))).comp (rescale hs hu)
  refine (((A.T p s).continuous.tendsto _ |>.comp hl).const_smul (factor s u)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (rescale hs hu).eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))] with t ht ht'
  exact A.factor_pair hw hs hp hu hx hy hxy ht ht'

/-- Translate a thermal eigenvector by an affine contraction with scale s. -/
def atCenter (p : ℂ) (s : ℝ) (v : H) : H :=
  (↑(s ^ (-(4 / 5 : ℝ)) : ℝ) : ℂ) • A.T p s v

/-- One choice of auxiliary scale for a point of the open unit disk. -/
def center (p : ℂ) (v : H) : H := A.atCenter p ((1 - ‖p‖) / 8) v

private theorem atCenter_lt {v : H}
    (hv : ∀ r : ℝ, 0 < r → r < 1 → S.D r v = (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • v)
    (ht : 0 < t) (hts : t < s) (hp : ‖p‖ + s < 1) : A.atCenter p t v = A.atCenter p s v := by
  have hs := ht.trans hts
  have hr := div_pos ht hs
  have hr' := (div_lt_one hs).mpr hts
  have he := A.affine_dilate p s (Complex.ofReal_ne_zero.mpr hs.ne')
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hs.le]) (t/s) hr hr' v
  rw [hv _ hr hr', map_smul, ← Complex.ofReal_mul, mul_div_cancel₀ t hs.ne'] at he
  rw [atCenter, atCenter, ← he, smul_smul, ← Complex.ofReal_mul,
    Real.div_rpow ht.le hs.le, ← mul_div_assoc, ← Real.rpow_add ht, neg_add_cancel,
    Real.rpow_zero, Real.rpow_neg hs.le, one_div]

/-- The auxiliary scale drops out by the dilation eigenvalue equation. -/
theorem atCenter_eq_center {v : H}
    (hv : ∀ r : ℝ, 0 < r → r < 1 → S.D r v = (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • v)
    (hs : 0 < s) (hp : ‖p‖ + s < 1) : A.atCenter p s v = A.center p v := by
  unfold center
  rcases lt_trichotomy s ((1 - ‖p‖) / 8) with h | h | h
  · exact A.atCenter_lt hv hs h (by linarith)
  · rw [h]
  · exact (A.atCenter_lt hv (by linarith) h hp).symm

theorem center_smul (p : ℂ) (c : ℂ) (v : H) : A.center p (c • v) = c • A.center p v := by
  rw [center, atCenter, map_smul, smul_comm, center, atCenter]

/-- A single positive amplitude and unit thermal state describe all shapes at all
centers. The unit-distance pair fixes the phase of the state. -/
theorem thermal_scalar (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    (hd : Dense (Submodule.span ℂ {w | ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y ∧ W x y = w} : Set H))
    (hn : S.P (4/5) (W (1/2) (-(1/2))) ≠ 0) :
    Module.finrank ℂ (LinearMap.range (S.P (4/5)).toLinearMap) = 1 ∧
    ∃ (c : ℝ) (ε : H), 0 < c ∧ ‖ε‖ = 1 ∧
      S.P (4/5) (W (1/2) (-(1/2))) = (c : ℂ) • ε ∧
      (∀ r : ℝ, 0 < r → r < 1 → S.D r ε = (↑(r ^ (4/5 : ℝ) : ℝ) : ℂ) • ε) ∧
      ∀ p x y : ℂ, ‖p‖ < 1 → x ≠ y →
        Tendsto (fun t : ℝ ↦ (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (p + t * x) (p + t * y))
          (𝓝[>] 0) (𝓝 ((↑(c * ‖x-y‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • A.center p ε)) := by
  let v := S.P (4/5) (W (1/2) (-(1/2)))
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hn
  have hc : (↑‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  let ε := (↑‖v‖ : ℂ)⁻¹ • v
  have hε : v = (↑‖v‖ : ℂ) • ε := by
    unfold ε
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨A.thermal_rank h rot hw hd hn, ‖v‖, ε, hv, ?_, hε, ?_, ?_⟩
  · unfold ε
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le, inv_mul_cancel₀ hv.ne']
  · intro r hr hr'
    unfold ε v
    rw [map_smul, S.atom _ _ (h _) _ hr hr', smul_comm]
  intro p x y hp hxy
  have hs : 0 < (1 - ‖p‖) / 8 := by linarith
  have hps : ‖p‖ + (1 - ‖p‖) / 8 < 1 := by linarith
  rw [mul_comm ‖v‖, Complex.ofReal_mul, mul_smul, ← A.center_smul, ← hε]
  exact A.scalar_fusion h rot hw hs hps hxy

/-- The rescaled diagonal matrix element tends to the squared amplitude after
removal of the shape factor. Only a two-sided estimate was needed to show it is positive. -/
theorem overlap_normalization (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    {c : ℝ} {ε : H} (hc : 0 < c) (hε : ‖ε‖ = 1)
    (hwit : S.P (4/5) (W (1/2) (-(1/2))) = (c : ℂ) • ε)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    Tendsto (fun t : ℝ ↦ ‖x-y‖ ^ (-16 / 15 : ℝ) *
      (t ^ (-(4 / 5 : ℝ)) * (⟪W x y, S.D t (W x y)⟫_ℂ).re)) (𝓝[>] 0) (𝓝 (c ^ 2)) := by
  have hlim := (Complex.continuous_re.tendsto _).comp
    (tendsto_const_nhds (x := W x y) |>.inner (S.strong h (W x y)))
  have he : (⟪W x y, S.P (4/5) (W x y)⟫_ℂ).re = ‖S.P (4/5) (W x y)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← A.project_symm h,
      S.nested _ _ le_rfl]
    rfl
  have hn := norm_sub_pos_iff.mpr hxy
  have e : ‖x-y‖ ^ (-16 / 15 : ℝ) * (⟪W x y, S.P (4/5) (W x y)⟫_ℂ).re = c ^ 2 := by
    rw [he, A.project_shape h rot hw hx hy hxy, hwit, norm_smul, norm_smul, hε, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn.le _), mul_pow, ← mul_assoc, sq (‖x-y‖ ^ _),
      ← Real.rpow_add hn, ← Real.rpow_add hn, show (-16 / 15 : ℝ) + (8 / 15 + 8 / 15) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [← e]
  simpa only [Function.comp_def, scaled, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    using hlim.const_mul (‖x-y‖ ^ (-16 / 15 : ℝ))

/-- Uniformity in the center and the ordered shape on compact sets away from
collision and the disk boundary. The contraction and continuity assumptions
are only needed for this strengthening of the pointwise limit. -/
theorem scalar_fusion_compact (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    (hc : ContinuousOn (fun z : ℂ × ℂ ↦ W z.1 z.2) {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2})
    (ht : ∀ (p : ℂ) (s : ℝ), 0 < s → ‖p‖ + s < 1 → ∀ v, ‖A.T p s v‖ ≤ ‖v‖)
    {K : Set (ℂ × ℂ × ℂ)} (hk : IsCompact K)
    (hd : ∀ z ∈ K, ‖z.1‖ < 1 ∧ z.2.1 ≠ z.2.2) :
    TendstoUniformlyOn
      (fun (t : ℝ) (z : ℂ × ℂ × ℂ) ↦ (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) •
        W (z.1 + t * z.2.1) (z.1 + t * z.2.2))
      (fun z ↦ (↑(‖z.2.1-z.2.2‖ ^ (8/15 : ℝ) : ℝ) : ℂ) •
        A.center z.1 (S.P (4/5) (W (1/2) (-(1/2))))) (𝓝[>] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  by_cases hK : K.Nonempty
  swap
  · exact Eventually.of_forall fun _ z hz ↦ (hK ⟨z, hz⟩).elim
  obtain ⟨m, hm, hmax⟩ := hk.exists_isMaxOn hK continuous_fst.norm.continuousOn
  let s := (1 - ‖m.1‖) / 2
  have hs : 0 < s := half_pos (sub_pos.mpr (hd m hm).1)
  have hp (z) (hz : z ∈ K) : ‖z.1‖ + s < 1 := by
    have hzm : ‖z.1‖ ≤ ‖m.1‖ := hmax hz
    unfold s
    linarith [(hd m hm).1]
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hC0 := (norm_nonneg _).trans (hC m hm)
  let u := (1 + C)⁻¹
  have hu : 0 < u := by unfold u; positivity
  let shape (z : ℂ × ℂ × ℂ) := ((u : ℂ) * z.2.1, (u : ℂ) * z.2.2)
  have hmap : Set.MapsTo shape K {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2} := by
    intro z hz
    have hbound : ‖z.2.1‖ ≤ C ∧ ‖z.2.2‖ ≤ C := by
      simpa only [Prod.norm_def, max_le_iff] using hC z hz
    refine ⟨?_, ?_, (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hu.ne')).ne (hd z hz).2⟩
    all_goals
      dsimp only [shape]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, ← div_eq_inv_mul,
        div_lt_one (by positivity)]
      linarith
  have hcont : Continuous shape :=
    (continuous_const.mul continuous_snd.fst).prodMk (continuous_const.mul continuous_snd.snd)
  have hcompact := hk.image_of_continuousOn (hc.comp hcont.continuousOn hmap)
  have hlim := S.strong_compact h hcompact
  have hpos : 0 < ‖factor s u‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hu _)).ne')
  have hstep := (rescale hs hu).eventually
    (Metric.tendstoUniformlyOn_iff.mp hlim _ (div_pos hδ hpos))
  filter_upwards [self_mem_nhdsWithin, (rescale hs hu).eventually
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)), hstep] with t ht0 ht1 ht'
  intro z hz
  obtain ⟨hx, hy, _⟩ := hmap hz
  have hxy := (hd z hz).2
  have ht'' := (lt_div_iff₀' hpos).mp (ht' _ (Set.mem_image_of_mem _ hz))
  rw [← A.atCenter_eq_center (S.atom _ _ (h _)) hs (hp z hz), atCenter,
    ← A.factor_projection h rot hw z.1 s hu hx hy hxy,
    ← A.factor_pair hw hs (hp z hz) hu hx hy hxy ht0 ht1, dist_eq_norm, ← smul_sub,
    ← map_sub, norm_smul]
  rw [dist_eq_norm] at ht''
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht _ _ hs (hp z hz) _) hpos.le) ht''

/-- Compact-uniform convergence with the same normalized state and amplitude as in
`thermal_scalar`. The ordered shape can vary independently of the disk center. -/
theorem thermal_scalar_compact (h : ∀ v, S.Above (4/5) v) (rot : A.Scalar) (hw : A.PairLaw W)
    {c : ℝ} {ε : H} (hwit : S.P (4/5) (W (1/2) (-(1/2))) = (c : ℂ) • ε)
    (hc : ContinuousOn (fun z : ℂ × ℂ ↦ W z.1 z.2) {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧ z.1 ≠ z.2})
    (ht : ∀ (p : ℂ) (s : ℝ), 0 < s → ‖p‖ + s < 1 → ∀ v, ‖A.T p s v‖ ≤ ‖v‖)
    {K : Set (ℂ × ℂ × ℂ)} (hk : IsCompact K)
    (hd : ∀ z ∈ K, ‖z.1‖ < 1 ∧ z.2.1 ≠ z.2.2) :
    TendstoUniformlyOn
      (fun (t : ℝ) (z : ℂ × ℂ × ℂ) ↦ (↑(t ^ (-8 / 15 : ℝ) : ℝ) : ℂ) •
        W (z.1 + t * z.2.1) (z.1 + t * z.2.2))
      (fun z ↦ (↑(c * ‖z.2.1-z.2.2‖ ^ (8/15 : ℝ) : ℝ) : ℂ) • A.center z.1 ε) (𝓝[>] 0) K := by
  simpa only [hwit, center_smul, smul_smul, Complex.ofReal_mul, mul_comm (c : ℂ)]
    using A.scalar_fusion_compact h rot hw hc ht hk hd

end DiskAction

end StatMech.RadialGap.Spectrum
