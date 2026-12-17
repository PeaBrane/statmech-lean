module

public import StatMech.Analysis.GaussUnique
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pfaff's transformation of the Gauss hypergeometric germ at zero. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech

variable {a b c z : ℂ} {f : ℂ → ℂ}

namespace Pfaff

private def v (x : ℂ) := (1 - x)⁻¹
private def t (x : ℂ) := x / (x - 1)
private def w (a x : ℂ) := (1 - x) ^ (-a)

private theorem v_deriv (hs : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt v (v z ^ 2) z := by
  have h := ((hasDerivAt_id' z).const_sub 1).inv (Complex.slitPlane_ne_zero hs)
  simp only [neg_neg, one_div] at h
  unfold v
  rw [inv_pow]
  exact h

private theorem t_deriv (hs : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt t (-(v z ^ 2)) z := by
  have hn := Complex.slitPlane_ne_zero hs
  have hn' : z - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
  refine ((v_deriv hs).const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (sub_ne_zero.mp hn')] with x hx
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold t v
  rw [show x - 1 = -(1 - x) by ring]
  field_simp
  ring

private theorem w_deriv (a : ℂ) (hs : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (w a) (w a z * (a * v z)) z := by
  have h := ((hasDerivAt_id' z).const_sub 1).cpow_const (c := -a) hs
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hs), Complex.cpow_one] at h
  convert h using 1
  · rfl
  unfold w v
  rw [div_eq_mul_inv]
  ring

private theorem first (a : ℂ) (hs : 1 - z ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f (t z)) :
    deriv (fun x ↦ w a x * f (t x)) z =
      w a z * (a * v z * f (t z) - v z ^ 2 * deriv f (t z)) := by
  have h := hf.differentiableAt.hasDerivAt.comp z (t_deriv hs)
  refine ((w_deriv a hs).fun_mul h).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

private theorem second (a : ℂ) (hs : 1 - z ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f (t z)) :
    deriv (deriv (fun x ↦ w a x * f (t x))) z =
      w a z * (a * (a + 1) * v z ^ 2 * f (t z) -
        2 * (a + 1) * v z ^ 3 * deriv f (t z) + v z ^ 4 * deriv (deriv f) (t z)) := by
  have ht := t_deriv hs
  have hv := v_deriv hs
  have h₁ := ((hv.const_mul a).fun_mul (hf.differentiableAt.hasDerivAt.comp z ht))
  have h₂ := (hv.fun_pow 2).fun_mul (hf.deriv.differentiableAt.hasDerivAt.comp z ht)
  have hd := (w_deriv a hs).fun_mul (h₁.sub h₂)
  have he : deriv (fun x ↦ w a x * f (t x)) =ᶠ[𝓝 z]
      fun x ↦ w a x * (a * v x * f (t x) - v x ^ 2 * deriv f (t x)) := by
    filter_upwards [ht.continuousAt.eventually hf.eventually_analyticAt,
      (continuous_const.sub continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hs)] with x hx hx'
    exact first a hx' hx
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp only [Function.comp_apply, Pi.sub_apply, Nat.cast_ofNat]
  ring

private theorem transport {u p q r : ℂ} (hn : 1 - z ≠ 0)
    (he : t z * (1 - t z) * r + (c - (a + (c - b) + 1) * t z) * q - a * (c - b) * p = 0) :
    z * (1 - z) * (u * (a * (a + 1) * v z ^ 2 * p -
      2 * (a + 1) * v z ^ 3 * q + v z ^ 4 * r)) +
      (c - (a + b + 1) * z) * (u * (a * v z * p - v z ^ 2 * q)) - a * b * (u * p) = 0 := by
  calc
    _ = -(u * v z) * (t z * (1 - t z) * r +
        (c - (a + (c - b) + 1) * t z) * q - a * (c - b) * p) := by
      unfold v t
      rw [show z - 1 = -(1 - z) by ring]
      field_simp
      ring
    _ = 0 := by rw [he, mul_zero]

end Pfaff

/-- The Pfaff substitution transports any analytic solution of the transformed
Gauss equation. The slit-plane condition fixes the power branch. -/
theorem gauss_pfaff_transform (hs : 1 - z ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f (z / (z - 1)))
    (he : let t := z / (z - 1)
          t * (1 - t) * deriv (deriv f) t + (c - (a + (c - b) + 1) * t) * deriv f t -
            a * (c - b) * f t = 0) :
    let g := fun x : ℂ ↦ (1 - x) ^ (-a) * f (x / (x - 1))
    z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z -
      a * b * g z = 0 := by
  let g := fun x ↦ Pfaff.w a x * f (Pfaff.t x)
  change z * (1 - z) * deriv (deriv g) z + (c - (a + b + 1) * z) * deriv g z -
    a * b * g z = 0
  unfold g
  rw [Pfaff.second a hs hf, Pfaff.first a hs hf]
  exact Pfaff.transport (Complex.slitPlane_ne_zero hs) he

/-- Pfaff's identity as an equality of germs. The lower parameter must avoid
nonpositive integers. Either upper parameter may give a terminating series. -/
theorem gauss_pfaff (hc : ∀ n : ℕ, (n : ℂ) ≠ -c) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  let F : ℂ → ℂ := ordinaryHypergeometric a (c - b) c
  let g := fun x : ℂ ↦ (1 - x) ^ (-a) * F (x / (x - 1))
  have hs : 1 - (0 : ℂ) ∈ Complex.slitPlane := by simp
  have ht : AnalyticAt ℂ (fun x : ℂ ↦ x / (x - 1)) 0 := by fun_prop (disch := norm_num)
  have hF : AnalyticAt ℂ F 0 := gauss_analyticAt (by simp)
  have h₁ : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) 0 := by fun_prop
  have hg : AnalyticAt ℂ g 0 :=
    (h₁.cpow (analyticAt_const (v := -a)) hs).mul (hF.comp_of_eq ht (by simp))
  have hg₀ : g 0 = 1 := by simp [g, F, ordinaryHypergeometric_zero]
  suffices ∀ᶠ z in 𝓝 (0 : ℂ), g z = ordinaryHypergeometric a b c z from
    this.mono fun _ hz ↦ hz.symm
  apply gauss_unique hc hg hg₀
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z / (z - 1)‖ < 1 :=
    ht.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs),
    hsmall] with x hx hx'
  exact gauss_pfaff_transform (a := a) (b := b) (c := c) (f := F) hx
    (gauss_analyticAt hx') (gauss_ode hc hx')

/-- The same identity throughout the common region of the two open series disks.
The real-part bound places z closer to 0 than to 1. -/
theorem gauss_pfaff_of_re_lt_half (hc : ∀ n : ℕ, (n : ℂ) ≠ -c)
    (hz : ‖z‖ < 1) (hr : z.re < 1 / 2) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  let U := Metric.ball (0 : ℂ) 1 ∩ {x : ℂ | x.re < 1 / 2}
  have hu : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_re_lt _)
  have hl : AnalyticOnNhd ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) U :=
    fun _ hx ↦ gauss_analyticAt (by simpa [Metric.mem_ball] using hx.1)
  have hg : AnalyticOnNhd ℂ (fun x : ℂ ↦
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))) U := by
    intro x hx
    have hxr : x.re < 1 / 2 := hx.2
    have hs : 1 - x ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hd : ‖x‖ < ‖x - 1‖ := by
      have h := Complex.sq_norm_sub_sq_im (x - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re] at h
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith [Complex.sq_norm_sub_sq_im x]
    have hp := (norm_nonneg x).trans_lt hd
    have hnorm : ‖x / (x - 1)‖ < 1 := by rwa [norm_div, div_lt_one hp]
    have ht : AnalyticAt ℂ (fun y : ℂ ↦ y / (y - 1)) x :=
      analyticAt_id.fun_div (analyticAt_id.fun_sub analyticAt_const) (norm_pos_iff.mp hp)
    have h₁ : AnalyticAt ℂ (fun y : ℂ ↦ 1 - y) x := by fun_prop
    exact (h₁.cpow analyticAt_const hs).mul
      ((gauss_analyticAt (a := a) (b := c - b) (c := c) hnorm).comp
        (f := fun y : ℂ ↦ y / (y - 1)) ht)
  exact hl.eqOn_of_preconnected_of_eventuallyEq hg hu.isPreconnected
    (show (0 : ℂ) ∈ U by norm_num [U, Metric.mem_ball]) (gauss_pfaff hc)
    ⟨by simpa [Metric.mem_ball] using hz, hr⟩

end StatMech
