module

public import StatMech.Analysis.GaussUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Gauss's quadratic transformation at the ordinary hypergeometric germ. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech

variable {a b t : ℂ} {f g : ℂ → ℂ}

namespace Quadratic

private def φ (t : ℂ) := 4 * t / (1 + t) ^ 2
private def w (a t : ℂ) := (1 + t) ^ (2 * a)
private def sqr (t : ℂ) := t ^ 2

private theorem second_comp (hf : AnalyticAt ℂ f (g t)) (hg : AnalyticAt ℂ g t) :
    deriv (deriv (f ∘ g)) t = deriv (deriv f) (g t) * deriv g t * deriv g t +
      deriv f (g t) * deriv (deriv g) t := by
  have d := hf.deriv.differentiableAt.hasDerivAt.comp t hg.differentiableAt.hasDerivAt
  refine ((d.fun_mul hg.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hg.continuousAt.eventually hf.eventually_analyticAt,
    hg.eventually_analyticAt] with x hfx hgx
  exact deriv_comp x hfx.differentiableAt hgx.differentiableAt

private theorem second_mul (hf : AnalyticAt ℂ f t) (hg : AnalyticAt ℂ g t) :
    deriv (deriv (fun x ↦ f x * g x)) t =
      deriv (deriv f) t * g t + deriv f t * deriv g t +
        (deriv f t * deriv g t + f t * deriv (deriv g) t) := by
  have dl := hf.deriv.differentiableAt.hasDerivAt.fun_mul hg.differentiableAt.hasDerivAt
  have dr := hf.differentiableAt.hasDerivAt.fun_mul hg.deriv.differentiableAt.hasDerivAt
  refine ((dl.fun_add dr).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
  exact deriv_fun_mul hfx.differentiableAt hgx.differentiableAt

private theorem deriv_φ (hn : 1 + t ≠ 0) : deriv φ t = 4 * (1 - t) / (1 + t) ^ 3 := by
  have d := ((hasDerivAt_id' t).const_mul 4).fun_div
    (((hasDerivAt_id' t).const_add 1).fun_pow 2) (pow_ne_zero _ hn)
  refine d.deriv.trans ?_
  norm_num
  field_simp
  ring

private theorem second_φ (hn : 1 + t ≠ 0) :
    deriv (deriv φ) t = 8 * (t - 2) / (1 + t) ^ 4 := by
  have d := (((hasDerivAt_id' t).const_sub 1).const_mul 4).fun_div
    (((hasDerivAt_id' t).const_add 1).fun_pow 3) (pow_ne_zero _ hn)
  have he : deriv φ =ᶠ[𝓝 t] fun x ↦ 4 * (1 - x) / (1 + x) ^ 3 := by
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne hn]
      with x hx
    exact deriv_φ hx
  refine (d.congr_of_eventuallyEq he).deriv.trans ?_
  norm_num
  field_simp
  ring

private theorem deriv_one_add_cpow (r : ℂ) (hs : 1 + t ∈ Complex.slitPlane) :
    HasDerivAt (fun x : ℂ ↦ (1 + x) ^ r) (r * (1 + t) ^ (r - 1)) t := by
  simpa using ((hasDerivAt_id' t).const_add 1).cpow_const (c := r) hs

private theorem deriv_w (a : ℂ) (hs : 1 + t ∈ Complex.slitPlane) :
    deriv (w a) t = 2 * a * (1 + t) ^ (2 * a - 1) :=
  (deriv_one_add_cpow (2 * a) hs).deriv

private theorem second_w (a : ℂ) (hs : 1 + t ∈ Complex.slitPlane) :
    deriv (deriv (w a)) t = 2 * a * ((2 * a - 1) * (1 + t) ^ (2 * a - 1 - 1)) := by
  refine (((deriv_one_add_cpow (2 * a - 1) hs).const_mul (2 * a)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds hs)] with x hx
  exact deriv_w a hx

private theorem deriv_sqr (x : ℂ) : deriv sqr x = 2 * x := by
  exact (hasDerivAt_pow 2 x).deriv.trans (by norm_num)

private theorem second_sqr (x : ℂ) : deriv (deriv sqr) x = 2 := by
  rw [funext deriv_sqr]
  simp

-- Clearing the denominators in the pullback gives the same operator on both sides.
private def L (a b t : ℂ) (f : ℂ → ℂ) : ℂ :=
  t * (1 - t) * (1 + t) ^ 2 * deriv (deriv f) t +
    2 * (1 + t) * (b - 2 * a * t + (b - 1) * t ^ 2) * deriv f t -
    4 * (1 - t) * a * b * f t

private theorem pullback (a b : ℂ) (hn : 1 + t ≠ 0) (hg : AnalyticAt ℂ g (φ t)) :
    L a b t (g ∘ φ) = 4 * (1 - t) * (φ t * (1 - φ t) * deriv (deriv g) (φ t) +
      (2 * b - (a + b + 1) * φ t) * deriv g (φ t) - a * b * g (φ t)) := by
  have ht : AnalyticAt ℂ φ t := by unfold φ; fun_prop (disch := exact pow_ne_zero _ hn)
  unfold L
  rw [second_comp hg ht, deriv_comp t hg.differentiableAt ht.differentiableAt, deriv_φ hn,
    second_φ hn, Function.comp_apply]
  generalize deriv (deriv g) (φ t) = r
  generalize deriv g (φ t) = q
  generalize g (φ t) = p
  unfold φ
  field_simp
  ring

private theorem product (hs : 1 + t ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f (sqr t))
    (he : sqr t * (1 - sqr t) * deriv (deriv f) (sqr t) +
      (b + 1 / 2 - (a + (a - b + 1 / 2) + 1) * sqr t) * deriv f (sqr t) -
      a * (a - b + 1 / 2) * f (sqr t) = 0) :
    L a b t (fun x ↦ w a x * (f ∘ sqr) x) = 0 := by
  have ht : AnalyticAt ℂ sqr t := by unfold sqr; fun_prop
  have hw : AnalyticAt ℂ (w a) t :=
    (analyticAt_const.fun_add analyticAt_id).cpow analyticAt_const hs
  have hn := Complex.slitPlane_ne_zero hs
  unfold L
  rw [second_mul hw (hf.comp ht), deriv_fun_mul hw.differentiableAt
    (hf.comp ht).differentiableAt, second_comp hf ht,
    deriv_comp t hf.differentiableAt ht.differentiableAt, deriv_sqr, second_sqr,
    deriv_w a hs, second_w a hs]
  simp only [Function.comp_apply, Complex.cpow_sub _ _ hn, Complex.cpow_one]
  generalize deriv (deriv f) (sqr t) = r at he ⊢
  generalize deriv f (sqr t) = q at he ⊢
  generalize f (sqr t) = p at he ⊢
  trans 4 * t * (1 + t) * w a t * (sqr t * (1 - sqr t) * r +
      (b + 1 / 2 - (a + (a - b + 1 / 2) + 1) * sqr t) * q - a * (a - b + 1 / 2) * p)
  · unfold w sqr
    field_simp
    ring
  · rw [he, mul_zero]

end Quadratic

open Quadratic

/-- The quadratic pullback transports the Gauss equation wherever the chosen branch of
the prefactor is analytic and the change of variable is unramified. -/
theorem gauss_quadratic_transform (hs : 1 + t ∈ Complex.slitPlane) (hm : 1 - t ≠ 0)
    (hf : AnalyticAt ℂ f (t ^ 2)) (hg : AnalyticAt ℂ g (4 * t / (1 + t) ^ 2))
    (hfg : (fun x : ℂ ↦ g (4 * x / (1 + x) ^ 2)) =ᶠ[𝓝 t]
      fun x ↦ (1 + x) ^ (2 * a) * f (x ^ 2))
    (he : let u := t ^ 2
          u * (1 - u) * deriv (deriv f) u +
            (b + 1 / 2 - (a + (a - b + 1 / 2) + 1) * u) * deriv f u -
            a * (a - b + 1 / 2) * f u = 0) :
    let z := 4 * t / (1 + t) ^ 2
    z * (1 - z) * deriv (deriv g) z + (2 * b - (a + b + 1) * z) * deriv g z -
      a * b * g z = 0 := by
  change g ∘ φ =ᶠ[𝓝 t] fun x ↦ w a x * (f ∘ sqr) x at hfg
  have hz : L a b t (g ∘ φ) = 0 := by
    unfold L
    rw [hfg.deriv.deriv.self_of_nhds, hfg.deriv.self_of_nhds, hfg.self_of_nhds]
    exact product (a := a) (b := b) (f := f) hs hf he
  rw [pullback a b (Complex.slitPlane_ne_zero hs) hg] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hm)

/-- Gauss's quadratic transformation as an equality of analytic germs at zero.
Only the two lower parameters are restricted. -/
theorem gauss_quadratic (hc : ∀ n : ℕ, (n : ℂ) ≠ -(2 * b))
    (hd : ∀ n : ℕ, (n : ℂ) ≠ -(b + 1 / 2)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ordinaryHypergeometric a b (2 * b) (4 * t / (1 + t) ^ 2) =
      (1 + t) ^ (2 * a) * ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (t ^ 2) := by
  let F : ℂ → ℂ := ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2)
  let H := fun x ↦ w a x * F (sqr x)
  have hF : AnalyticAt ℂ F 0 := gauss_analyticAt (by simp)
  have hs : 1 + (0 : ℂ) ∈ Complex.slitPlane := by simp
  have h₁ : AnalyticAt ℂ (fun x : ℂ ↦ 1 + x) 0 := by fun_prop
  have h₂ : AnalyticAt ℂ sqr 0 := by unfold sqr; fun_prop
  have hH : AnalyticAt ℂ H 0 :=
    (h₁.cpow (analyticAt_const (v := 2 * a)) hs).mul (hF.comp_of_eq h₂ (by simp [sqr]))
  -- Work in the local coordinate z = φ(t), whose derivative at the origin is four.
  have hφ : AnalyticAt ℂ φ 0 := by unfold φ; fun_prop (disch := norm_num)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hn : deriv φ 0 ≠ 0 := by rw [deriv_φ (by simp)]; norm_num
  let ψ := hφ.hasStrictDerivAt.localInverse _ _ _ hn
  have hψ : AnalyticAt ℂ ψ 0 := hφ₀ ▸ hφ.analyticAt_localInverse hn
  have hleft : ∀ᶠ x in 𝓝 (0 : ℂ), ψ (φ x) = x :=
    hφ.hasStrictDerivAt.eventually_left_inverse hn
  have hψ₀ : ψ 0 = 0 := by simpa only [hφ₀] using hleft.self_of_nhds
  let G := H ∘ ψ
  have hG : AnalyticAt ℂ G 0 := hH.comp_of_eq hψ hψ₀
  have hG₀ : G 0 = 1 := by simp [G, hψ₀, H, w, F, sqr, ordinaryHypergeometric_zero]
  have hcomp : G ∘ φ =ᶠ[𝓝 (0 : ℂ)] H := hleft.mono fun _ hx ↦ congrArg H hx
  have hmap : map φ (𝓝 0) = 𝓝 0 := (hφ.hasStrictDerivAt.map_nhds_eq hn).trans (by rw [hφ₀])
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), G z = ordinaryHypergeometric a b (2 * b) z := by
    apply gauss_unique hc hG hG₀
    rw [← hmap, eventually_map]
    have hsmall : ∀ᶠ x in 𝓝 (0 : ℂ), ‖sqr x‖ < 1 :=
      h₂.continuousAt.norm.eventually (gt_mem_nhds (by simp [sqr]))
    have hgm : ∀ᶠ x in 𝓝 (0 : ℂ), AnalyticAt ℂ G (φ x) := by
      rw [← eventually_map, hmap]
      exact hG.eventually_analyticAt
    filter_upwards [h₁.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs),
      (continuous_const.sub continuous_id).continuousAt.eventually_ne
        (show 1 - (0 : ℂ) ≠ 0 by simp), hcomp.eventuallyEq_nhds, hsmall, hgm]
      with x hx hm he hfx hgx
    exact gauss_quadratic_transform (a := a) (b := b) (f := F) (g := G)
      hx hm (gauss_analyticAt hfx) hgx he (gauss_ode hd hfx)
  rw [← hmap, eventually_map] at hu
  filter_upwards [hu, hcomp] with x hx he
  exact hx.symm.trans he

end StatMech
