module

public import StatMech.CFT.Doublets
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuation of the doublet crossing identity

A charged doublet extending to both open half-planes determines the regular doublet
through the connection on the lens. Two local branch identities then determine the
crossing identity on the whole upper half-plane. No extension across the real axis
is required.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.FourSpin
open Channel Concrete

variable {f g : ℂ → Doublet} {z t : ℂ}

/-- A one-sided identity near a boundary point suffices on an open convex region. -/
private theorem continue_side {S : Set ℂ} (ho : IsOpen S) (hc : Convex ℝ S)
    (ht : t ∈ closure S) (hf : AnalyticOnNhd ℂ f S) (hg : AnalyticOnNhd ℂ g S)
    (he : ∀ᶠ x in 𝓝 t, x ∈ S → f x = g x) : Set.EqOn f g S := by
  obtain ⟨x, hx, he'⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    he.eventually_nhds).exists
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected hx ?_
  filter_upwards [ho.mem_nhds hx, he'] with y hy hey
  exact hey hy

private def disk : Set ℂ := {z | ‖z‖ < 1}

private theorem disk_open : IsOpen disk := isOpen_lt continuous_norm continuous_const

private theorem disk_convex : Convex ℝ disk := by
  simpa [Metric.ball, disk] using (convex_ball (0 : ℂ) 1)

private theorem continue_upper (ht : t.im = 0) (hd : ‖t‖ < 1)
    (hf : ∀ z : ℂ, 0 < z.im → ‖z‖ < 1 → AnalyticAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.im → ‖z‖ < 1 → AnalyticAt ℂ g z)
    (he : ∀ᶠ z in 𝓝 t, 0 < z.im → f z = g z) (hi : 0 < z.im) (hz : ‖z‖ < 1) :
    f z = g z := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine continue_side (disk_open.inter ho) (disk_convex.inter (convex_halfSpace_im_gt 0))
    (disk_open.inter_closure ⟨hd, ?_⟩) (fun x hx ↦ hf x hx.2 hx.1)
    (fun x hx ↦ hg x hx.2 hx.1) ?_ ⟨hz, hi⟩
  · simp [ht]
  exact he.mono fun _ h hx ↦ h hx.2

private theorem continue_lower (ht : t.im = 0) (hd : ‖t‖ < 1)
    (hf : ∀ z : ℂ, z.im < 0 → ‖z‖ < 1 → AnalyticAt ℂ f z)
    (hg : ∀ z : ℂ, z.im < 0 → ‖z‖ < 1 → AnalyticAt ℂ g z)
    (he : ∀ᶠ z in 𝓝 t, z.im < 0 → f z = g z) (hi : z.im < 0) (hz : ‖z‖ < 1) :
    f z = g z := by
  have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  refine continue_side (disk_open.inter ho) (disk_convex.inter (convex_halfSpace_im_lt 0))
    (disk_open.inter_closure ⟨hd, ?_⟩) (fun x hx ↦ hf x hx.2 hx.1)
    (fun x hx ↦ hg x hx.2 hx.1) ?_ ⟨hz, hi⟩
  · simp [ht]
  exact he.mono fun _ h hx ↦ h hx.2

private theorem middle : (1/2 : ℂ) ∈ lens := by
  rw [lens, Set.mem_ofPred_eq, show (1 : ℂ) - 1/2 = 1/2 by ring]
  norm_num [norm_div]

private theorem reflect_im (hi : z.im ≠ 0) : (1 - z).im ≠ 0 := by simpa using hi

private theorem nonreal_slit (hi : z.im ≠ 0) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (.inr hi)

private theorem linear_analytic (L : Doublet →ₗ[ℂ] Doublet) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun x ↦ L (f x)) z :=
  (L.toContinuousLinearMap.analyticAt (f z)).comp hf

private theorem chart_analytic (q : Channel) (hi : z.im ≠ 0) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (chart q) z :=
  (analyticAt_id.cpow (analyticAt_const (v := (order q : ℂ) / 15)) (nonreal_slit hi)).mul
    (analytic_residual q hz)

private theorem regular_analytic (hi : z.im ≠ 0) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ regularPair z :=
  (chart_analytic vacuum hi hz).prod (chart_analytic energy hi hz).neg

private theorem alternate_analytic (hi : z.im ≠ 0) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ alternatePair z := by
  have hw : 1 - z ∈ Complex.slitPlane := slit_of_norm_sub (by simpa using hz)
  have ht : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) z := by fun_prop
  have hp (r : ℂ) : AnalyticAt ℂ (fun x : ℂ ↦ x ^ r * (1 - x) ^ (4/15 : ℂ)) z :=
    (analyticAt_id.cpow (analyticAt_const (v := r)) (nonreal_slit hi)).mul
      (ht.cpow (analyticAt_const (v := (4/15 : ℂ))) hw)
  exact ((hp (-2/15)).mul (gauss_analyticAt hz)).prod ((hp (4/15)).mul (gauss_analyticAt hz))

variable (C : Connection) (X : ℂ → Doublet)
  (hX : ∀ z : ℂ, z.im ≠ 0 → AnalyticAt ℂ X z)
  (matchX : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < 1 → X z = chargedPair z)

include hX matchX in
/-- The regular doublet is recovered on both half-disks by reflecting the extension. -/
theorem regular_continuation (z : ℂ) (hi : z.im ≠ 0) (hz : ‖z‖ < 1) :
    C.W.symm (X (1 - z)) = regularPair z := by
  let f := fun w : ℂ ↦ C.W.symm (X (1 - w))
  have hf (w : ℂ) (hw : w.im ≠ 0) : AnalyticAt ℂ f w :=
    linear_analytic C.W.symm.toLinearMap
      ((hX _ (reflect_im hw)).comp (f := fun x : ℂ ↦ 1 - x) (by fun_prop))
  have he : ∀ᶠ w in 𝓝 (1/2 : ℂ), w.im ≠ 0 → f w = regularPair w := by
    filter_upwards [lens_open.mem_nhds middle] with w hw hiw
    rw [show f w = C.W.symm (X (1 - w)) by rfl, matchX _ (reflect_im hiw) hw.2,
      C.regular w hw, LinearEquiv.symm_apply_apply]
  have ht : (1/2 : ℂ).im = 0 := by norm_num
  rcases lt_or_gt_of_ne hi with h | h
  · exact continue_lower ht middle.1 (fun w hw _ ↦ hf w hw.ne)
      (fun _ hw ↦ regular_analytic hw.ne) (he.mono fun _ e hw ↦ e hw.ne) h hz
  exact continue_upper ht middle.1 (fun w hw _ ↦ hf w hw.ne')
    (fun _ hw ↦ regular_analytic hw.ne') (he.mono fun _ e hw ↦ e hw.ne') h hz

private theorem inverse_im (hi : z.im ≠ 0) : (1 / z).im ≠ 0 := by
  rw [one_div, Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hi)
    (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (nonreal_slit hi))).ne'

private theorem complement_flip (hi : z.im ≠ 0) : 1 - flip z = 1 / (1 - z) := by
  have hn := Complex.slitPlane_ne_zero (nonreal_slit (reflect_im hi))
  rw [flip, ← neg_sub 1 z]
  field_simp
  ring

private theorem flip_im (hi : z.im ≠ 0) : (flip z).im ≠ 0 := by
  have h := reflect_im (inverse_im (reflect_im hi))
  rwa [← complement_flip hi, sub_sub_cancel] at h

private def inversePair (z : ℂ) : Doublet :=
  z ^ (-2/15 : ℂ) • C.W.symm (X (1/z))

private theorem twist_analytic (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun x ↦ p • R (f x)) z :=
  (analyticAt_const (v := p)).smul (linear_analytic R hf)

private theorem reflect_analytic (hf : AnalyticAt ℂ f (1 - z)) :
    AnalyticAt ℂ (fun x ↦ f (1 - x)) z :=
  hf.comp (f := fun x : ℂ ↦ 1 - x) (by fun_prop)

include hX in
private theorem inverse_analytic (hi : z.im ≠ 0) : AnalyticAt ℂ (inversePair C X) z := by
  have hs := nonreal_slit hi
  have ht : AnalyticAt ℂ (fun x : ℂ ↦ 1 / x) z :=
    analyticAt_const.fun_div analyticAt_id (Complex.slitPlane_ne_zero hs)
  exact (analyticAt_id.cpow (analyticAt_const (v := (-2/15 : ℂ))) hs).smul
    (linear_analytic C.W.symm.toLinearMap ((hX _ (inverse_im hi)).comp ht))

include hX matchX in
private theorem inverse_germ :
    ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 →
      inversePair C X (1 - z) = (1 - z) ^ (-2/15 : ℂ) • regularPair (flip z) := by
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ‖flip z‖ < 1 :=
    flip_analytic.continuousAt.norm.eventually (gt_mem_nhds (by simp [flip_zero]))
  filter_upwards [hs] with z hz hi
  rw [← regular_continuation C X hX matchX _ (flip_im hi) hz, complement_flip hi]
  rfl

include hX matchX in
/-- Given the two local branch phases, the reflected charged doublets satisfy the
crossing relation everywhere in the upper half-plane. -/
theorem crossing_continuation
    (regular_lower : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      (1 - z) ^ (-2/15 : ℂ) • regularPair (flip z) = p • R (alternatePair z))
    (regular_upper : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im →
      alternatePair z = p • R ((1 - z) ^ (-2/15 : ℂ) • regularPair (flip z)))
    (z : ℂ) (hi : 0 < z.im) :
    z ^ (-2/15 : ℂ) • C.W.symm (X (1/z)) =
      p • R (C.J (p • R ((1 - z) ^ (-2/15 : ℂ) • C.W.symm (X (1/(1 - z)))))) := by
  let Y := inversePair C X
  have hy (x : ℂ) (hx : x.im ≠ 0) : AnalyticAt ℂ Y x := inverse_analytic C X hX hx
  have hr (x : ℂ) (hx : x.im ≠ 0) : AnalyticAt ℂ (fun w ↦ Y (1 - w)) x :=
    reflect_analytic (hy _ (reflect_im hx))
  have hl (x : ℂ) (hx : x.im < 0) (hd : ‖x‖ < 1) : Y (1 - x) = p • R (alternatePair x) := by
    refine continue_lower (f := fun w ↦ Y (1 - w)) (g := fun w ↦ p • R (alternatePair w))
      Complex.zero_im (by simp) (fun w hw _ ↦ hr w hw.ne)
      (fun _ hw hd ↦ twist_analytic (alternate_analytic hw.ne hd)) ?_ hx hd
    filter_upwards [inverse_germ C X hX matchX, regular_lower] with w hw h hw'
    exact (hw hw'.ne).trans (h hw')
  have hu (x : ℂ) (hx : 0 < x.im) (hd : ‖x‖ < 1) : alternatePair x = p • R (Y (1 - x)) := by
    refine continue_upper (f := alternatePair) (g := fun w ↦ p • R (Y (1 - w)))
      Complex.zero_im (by simp) (fun _ hw ↦ alternate_analytic hw.ne')
      (fun w hw _ ↦ twist_analytic (hr w hw.ne')) ?_ hx hd
    filter_upwards [inverse_germ C X hX matchX, regular_upper] with w hw h hw'
    rw [h hw', ← hw hw'.ne']
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  refine continue_side (f := Y) (g := fun w ↦ p • R (C.J (p • R (Y (1 - w)))))
    ho (convex_halfSpace_im_gt 0) (t := 1/2) (by norm_num)
    (fun w hw ↦ hy w (ne_of_gt hw))
    (fun w hw ↦ twist_analytic (linear_analytic C.J (twist_analytic (hr w (ne_of_gt hw)))))
    ?_ (show z ∈ {w : ℂ | 0 < w.im} from hi)
  filter_upwards [lens_open.mem_nhds middle] with w hw hiw
  have h := hl (1 - w) (by simpa using (show 0 < w.im from hiw)) hw.2
  rw [sub_sub_cancel, C.alternate w hw, hu w hiw hw.1] at h
  exact h

end StatMech.ThreeState.FourSpin
