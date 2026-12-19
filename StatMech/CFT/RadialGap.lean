module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The charged gap and the thermal floor

Revised three-state paper, §3, equations `rad:chargedgap`, `rad:scalarbounds` and
`rad:scalarfusion`.
Use the spectral calculus of D(r) = r^E through closed interval cutoffs. The spectrum
above a floor need not be discrete. Constants and radius cutoffs may depend on the word.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace StatMech.RadialGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral calculus inputs. P(b) is the projection onto energies at most b. -/
structure Spectrum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  D : ℝ → H →L[ℂ] H
  P : ℝ → H →L[ℂ] H
  nested : ∀ a b, a ≤ b → ∀ x, P b (P a x) = P a x
  right : ∀ a x, Tendsto (fun b ↦ P b x) (𝓝[>] a) (𝓝 (P a x))
  low : ∀ r, 0 < r → r < 1 → ∀ b x, r ^ b * ‖P b x‖ ^ 2 ≤ (⟪x, D r x⟫_ℂ).re
  tail : ∀ r, 0 < r → r < 1 → ∀ b x, ‖D r (x - P b x)‖ ≤ r ^ b * ‖x - P b x‖
  atom : ∀ a x, (∀ b < a, P b x = 0) → ∀ r, 0 < r → r < 1 →
    D r (P a x) = (↑(r ^ a : ℝ) : ℂ) • P a x

namespace Spectrum

variable (S : Spectrum H) {a b d η r : ℝ} {x : H}

def Decay (a : ℝ) (x : H) : Prop :=
  ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), (⟪x, S.D r x⟫_ℂ).re ≤ C * r ^ a

def Above (a : ℝ) (x : H) : Prop := ∀ b < a, S.P b x = 0

def scaled (a r : ℝ) : H →L[ℂ] H := (↑(r ^ (-a) : ℝ) : ℂ) • S.D r

private theorem small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
  Filter.Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))

/-- The projected mass is O(r^(a-b)) for every fixed b below the exponent. -/
theorem mass (h : S.Decay a x) (b : ℝ) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖S.P b x‖ ^ 2 ≤ C * r ^ (a - b) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hc, small] with r hr h0
  rw [Real.rpow_sub h0.1, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos h0.1 _), mul_comm]
  exact (S.low r h0.1 h0.2 b x).trans hr

theorem above_of_decay (h : S.Decay a x) : S.Above a x := by
  intro b hb
  obtain ⟨C, hc⟩ := S.mass h b
  have ht : Tendsto (fun r : ℝ ↦ C * r ^ (a - b)) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hb))).const_mul C
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds ht hc
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S.P b x)])

theorem dense_above {W : Set H} (hd : Dense (Submodule.span ℂ W : Set H))
    (h : ∀ w ∈ W, S.Decay a w) (v : H) : S.Above a v := by
  intro b hb
  have he : S.P b = 0 := ContinuousLinearMap.ext_on hd fun w hw ↦
    S.above_of_decay (h w hw) b hb
  rw [he]
  rfl

/-- The endpoint follows by approaching the cutoff from below. -/
theorem norm_le (h : S.Above a x) (hr : 0 < r) (hr' : r < 1) :
    ‖S.D r x‖ ≤ r ^ a * ‖x‖ := by
  have ht : Tendsto (fun b : ℝ ↦ r ^ b * ‖x‖) (𝓝[<] a) (𝓝 (r ^ a * ‖x‖)) :=
    (Real.continuous_const_rpow hr.ne').continuousWithinAt.tendsto.mul_const _
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  simpa only [h b hb, sub_zero] using S.tail r hr hr' b x

theorem scaled_le (h : S.Above b x) (hr : 0 < r) (hr' : r < 1) (a : ℝ) :
    ‖S.scaled a r x‖ ≤ r ^ (b - a) * ‖x‖ := by
  rw [scaled, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), sub_eq_add_neg b a, Real.rpow_add hr,
    mul_comm (r ^ b), mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.norm_le h hr hr') (Real.rpow_nonneg hr.le _)

theorem scaled_fixed (h : S.D r x = (↑(r ^ a : ℝ) : ℂ) • x) (hr : 0 < r) :
    S.scaled a r x = x := by
  rw [scaled, smul_apply, h, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]

/-- The estimate on individual charged words gives a uniform operator norm bound, even
if no bound on the word-dependent constants is available. Q is the origin spin projection. -/
theorem charged_gap {W : Set H} (hd : Dense (Submodule.span ℂ W : Set H))
    (Q : H →L[ℂ] H) (hq : ∀ v, ‖v - Q v‖ ≤ ‖v‖)
    (he : ∀ v, S.D r (Q v) = (↑(r ^ d : ℝ) : ℂ) • Q v)
    (h : ∀ w ∈ W, S.Decay (d + η) (w - Q w)) (hr : 0 < r) (hr' : r < 1) :
    ‖S.scaled d r - Q‖ ≤ r ^ η := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hr.le _)
  intro v
  have ha : S.Above (d + η) (v - Q v) := by
    intro b hb
    have hz : (S.P b).comp (ContinuousLinearMap.id ℂ H - Q) = 0 :=
      ContinuousLinearMap.ext_on hd fun w hw ↦ S.above_of_decay (h w hw) b hb
    exact DFunLike.congr_fun hz v
  have hs := S.scaled_le ha hr hr' d
  rw [map_sub, S.scaled_fixed (he v) hr, add_sub_cancel_left] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (hq v) (Real.rpow_nonneg hr.le _))

theorem scaled_tail (hr : 0 < r) (hr' : r < 1) (a b : ℝ) (x : H) :
    ‖S.scaled a r (x - S.P b x)‖ ≤ r ^ (b - a) * ‖x - S.P b x‖ := by
  rw [scaled, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), sub_eq_add_neg b a, Real.rpow_add hr,
    mul_comm (r ^ b), mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.tail r hr hr' b x) (Real.rpow_nonneg hr.le _)

/-- Strong convergence at the bottom of a possibly continuous spectrum. First take a
thin spectral band, then shrink the radius to suppress the rest of the spectrum. -/
theorem strong (h : ∀ v, S.Above a v) (x : H) :
    Tendsto (fun r ↦ S.scaled a r x) (𝓝[>] (0 : ℝ)) (𝓝 (S.P a x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε2 := half_pos hε
  have hnear := (Metric.tendsto_nhds.mp (S.right a x) _ hε2)
  have hgt : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hs⟩ := (hgt.and hnear).exists
  have ht : Tendsto (fun r : ℝ ↦ r ^ (b - a) * ‖x - S.P b x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hb)) :
          Tendsto (fun r : ℝ ↦ r ^ (b - a)) (𝓝[>] 0) (𝓝 0)).mul_const ‖x - S.P b x‖)
  filter_upwards [small, ht.eventually (gt_mem_nhds hε2)] with r hr ht'
  have hh := S.scaled_tail hr.1 hr.2 a b x
  have hl := S.scaled_le (h (S.P b x - S.P a x)) hr.1 hr.2 a
  rw [map_sub] at hh
  rw [map_sub, S.scaled_fixed (S.atom a x (h x) r hr.1 hr.2) hr.1, sub_self, Real.rpow_zero,
    one_mul] at hl
  rw [dist_eq_norm] at hs
  refine (dist_triangle _ (S.scaled a r (S.P b x)) _).trans_lt ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_lt_add (hh.trans_lt ht') (hl.trans_lt hs)).trans_eq (add_halves ε)

/-- The two-sided centered pair bound supplies an actual nonzero eigenprojection. -/
theorem thermal {W : Set H} (hd : Dense (Submodule.span ℂ W : Set H))
    (hu : ∀ w ∈ W, S.Decay a w) {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ a ≤ (⟪x, S.D r x⟫_ℂ).re) :
    S.P a x ≠ 0 ∧ (∀ v, Tendsto (fun r ↦ S.scaled a r v) (𝓝[>] (0 : ℝ)) (𝓝 (S.P a v))) ∧
    ∀ r, 0 < r → r < 1 → S.D r (S.P a x) = (↑(r ^ a : ℝ) : ℂ) • S.P a x := by
  have ha := S.dense_above hd hu
  refine ⟨?_, S.strong ha, S.atom a x (ha x)⟩
  have ht : Tendsto (fun r ↦ (⟪x, S.scaled a r x⟫_ℂ).re) (𝓝[>] (0 : ℝ))
      (𝓝 (⟪x, S.P a x⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (S.strong ha x))
  have hh : c ≤ (⟪x, S.P a x⟫_ℂ).re := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards [small, hl] with r hr h
    rw [scaled, smul_apply, inner_smul_right, Complex.re_ofReal_mul, Real.rpow_neg hr.1.le,
      ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _)]
    exact h
  intro he
  rw [he, inner_zero_right, Complex.zero_re] at hh
  exact hc.not_ge hh

/-- Deduce (chargedgap) from the diagonal instance of the relative error in
(crosscharged) after reflection against the origin spin and cancellation of r^d. -/
theorem charged_of_cross {W : Set H} {η : ℝ} (hd : Dense (Submodule.span ℂ W : Set H))
    (Q : H →L[ℂ] H) (ho : ∀ v, ⟪Q v, v - Q v⟫_ℂ = 0)
    (he : ∀ r : ℝ, 0 < r → r < 1 → ∀ v,
      S.D r (Q v) = (↑(r ^ (2 / 15 : ℝ) : ℝ) : ℂ) • Q v)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → ∀ x y, ⟪x, S.D r y⟫_ℂ = ⟪S.D r x, y⟫_ℂ)
    (hcross : ∀ w ∈ W, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (⟪w, S.D r w⟫_ℂ).re ≤ (1 + C * r ^ η) * r ^ (2 / 15 : ℝ) * ‖Q w‖ ^ 2)
    (hr : 0 < r) (hr' : r < 1) :
    ‖S.scaled (2 / 15) r - Q‖ ≤ r ^ η := by
  have hp (v : H) : ⟪v, Q v⟫_ℂ = ⟪Q v, Q v⟫_ℂ := by
    have h := ho v
    rw [inner_sub_right, sub_eq_zero] at h
    rw [← inner_conj_symm, h, inner_self_conj]
  apply S.charged_gap hd Q _ (he r hr hr') _ hr hr'
  swap
  · intro w hw
    obtain ⟨C, hc⟩ := hcross w hw
    refine ⟨C * ‖Q w‖ ^ 2, ?_⟩
    filter_upwards [hc, small] with t ht h
    have hzero : ⟪Q w, S.D t (w - Q w)⟫_ℂ = 0 := by
      rw [hs t h.1 h.2, he t h.1 h.2, inner_smul_left, ho, mul_zero]
    rw [inner_sub_left, hzero, sub_zero, map_sub, inner_sub_right, he t h.1 h.2,
      inner_smul_right, hp, Complex.sub_re, Complex.re_ofReal_mul, ← RCLike.re_to_complex
        (x := ⟪Q w, Q w⟫_ℂ), inner_self_eq_norm_sq, Real.rpow_add h.1]
    linarith
  · intro v
    have h := norm_sub_sq (𝕜 := ℂ) v (Q v)
    rw [hp, inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v, sq_nonneg ‖Q v‖]

/-- The two leading circle Fourier coefficients at the thermal floor rule out nonzero
integer angular weights. The inputs are the coefficients divided by squared radius. -/
theorem thermal_spin_zero (j : ℤ) (p q : ℝ → ℝ)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 (4 / 5 + j : ℝ)))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 (4 / 5 - j : ℝ)))
    (hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ p t ∧ 0 ≤ q t) : j = 0 := by
  have hl : 0 ≤ (4 / 5 + j : ℝ) := ge_of_tendsto hp (hn.mono fun _ h ↦ h.1)
  have hu : 0 ≤ (4 / 5 - j : ℝ) := ge_of_tendsto hq (hn.mono fun _ h ↦ h.2)
  have h₁ : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
  have h₂ : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

/-- Centered pair fusion at zero. The dilation law and two-sided estimates give a unit
thermal state and positive amplitude, with power 2d-a = -8/15. -/
theorem thermal_fusion {W : Set H} (hd : Dense (Submodule.span ℂ W : Set H))
    (hu : ∀ w ∈ W, S.Decay (4 / 5) w) {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (4 / 5 : ℝ) ≤ (⟪x, S.D r x⟫_ℂ).re)
    (pair : ℝ → H) (ha : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      S.D r x = (↑(r ^ (4 / 15 : ℝ) : ℝ) : ℂ) • pair r) :
    ∃ (A : ℝ) (ε : H), 0 < A ∧ ‖ε‖ = 1 ∧
      (∀ r : ℝ, 0 < r → r < 1 → S.D r ε = (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • ε) ∧
      Tendsto (fun r : ℝ ↦ (↑(r ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • pair r)
        (𝓝[>] 0) (𝓝 ((A : ℂ) • ε)) := by
  obtain ⟨hn, ht, he⟩ := S.thermal hd hu hc hl
  let y := S.P (4 / 5) x
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hn
  have hm : (↑‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  refine ⟨‖y‖, (↑‖y‖ : ℂ)⁻¹ • y, hy, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ hy.ne']
  · intro r hr hr'
    dsimp only [y]
    rw [map_smul, he r hr hr', smul_comm]
  · rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
    refine (ht x).congr' ?_
    filter_upwards [small, ha] with r hr h
    rw [scaled, smul_apply, h, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hr.1,
      show -(4 / 5 : ℝ) + 4 / 15 = -8 / 15 by norm_num]

/-- The projection in (chargedgap) is onto the single unit origin spin. -/
theorem charged_rank_one {W : Set H} (hd : Dense (Submodule.span ℂ W : Set H))
    {u : H} (hu : ‖u‖ = 1)
    (he : ∀ r : ℝ, 0 < r → r < 1 → S.D r u = (↑(r ^ (2 / 15 : ℝ) : ℝ) : ℂ) • u)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → ∀ x y, ⟪x, S.D r y⟫_ℂ = ⟪S.D r x, y⟫_ℂ)
    (hcross : ∀ w ∈ W, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (⟪w, S.D r w⟫_ℂ).re ≤ (1 + C * r ^ η) * r ^ (2 / 15 : ℝ) * ‖⟪u, w⟫_ℂ‖ ^ 2)
    (hr : 0 < r) (hr' : r < 1) :
    ‖S.scaled (2 / 15) r - InnerProductSpace.rankOne ℂ u u‖ ≤ r ^ η := by
  refine S.charged_of_cross hd _ ?_ ?_ hs ?_ hr hr'
  · intro v
    change ⟪⟪u, v⟫_ℂ • u, v - ⟪u, v⟫_ℂ • u⟫_ℂ = 0
    rw [inner_smul_left, inner_sub_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hu, mul_one, sub_self, mul_zero]
  · intro t h h' v
    change S.D t (⟪u, v⟫_ℂ • u) = _ • (⟪u, v⟫_ℂ • u)
    rw [map_smul, he t h h', smul_comm]
  · intro w hw
    obtain ⟨C, hc⟩ := hcross w hw
    refine ⟨C, ?_⟩
    filter_upwards [hc] with t ht
    have hn : ‖InnerProductSpace.rankOne ℂ u u w‖ = ‖⟪u, w⟫_ℂ‖ := by
      change ‖⟪u, w⟫_ℂ • u‖ = _
      rw [norm_smul, hu, mul_one]
    rw [hn]
    exact ht

end Spectrum
end StatMech.RadialGap
