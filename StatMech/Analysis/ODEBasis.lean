module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.LinearCombination

/-! Constant changes of basis between analytic solution pairs of a scalar second-order ODE. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech

/-- An analytic solution of a homogeneous equation, in the sign convention of Gauss's ODE. -/
def SolvesODEOn (U : Set ℂ) (A B C f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f U ∧ ∀ z ∈ U, A z * deriv (deriv f) z + B z * deriv f z - C z * f z = 0

variable {U : Set ℂ} {A B C f g h k : ℂ → ℂ}

/-- The Wronskian of two scalar functions of one complex variable. -/
def odeWronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ := deriv g z * f z - g z * deriv f z

private theorem analytic_wronskian (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (odeWronskian f g) U := by
  intro z hz
  exact ((hg z hz).deriv.fun_mul (hf z hz)).fun_sub ((hg z hz).fun_mul (hf z hz).deriv)

/-- A vanishing Wronskian implies proportionality. We only need to divide on a ball where
the first function is nonzero, then use the identity theorem on the full domain. -/
theorem proportional_of_wronskian_zero (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hne : ∃ z ∈ U, f z ≠ 0)
    (hw : ∀ z ∈ U, odeWronskian f g z = 0) : ∃ a : ℂ, ∀ z ∈ U, g z = a * f z := by
  obtain ⟨x, hx, hfx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.eventually_mem hx).and ((hf x hx).continuousAt.eventually_ne hfx))
  have hd : ∀ z ∈ Metric.ball x r, HasDerivAt (fun t ↦ g t / f t) 0 z := by
    intro z hz
    obtain ⟨hzU, hfz⟩ := hball hz
    have d := (hg z hzU).differentiableAt.hasDerivAt.fun_div
      (hf z hzU).differentiableAt.hasDerivAt hfz
    rw [show deriv g z * f z - g z * deriv f z = 0 from hw z hzU, zero_div] at d
    exact d
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz ↦ (hd z hz).deriv)
  have he : g =ᶠ[𝓝 x] fun z ↦ a * f z := by
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    exact (div_eq_iff (hball hz).2).mp (ha z hz)
  exact ⟨a, fun _ hz ↦ hg.eqOn_of_preconnected_of_eventuallyEq
    (fun z h ↦ analyticAt_const.fun_mul (hf z h)) hc hx he hz⟩

/-- Abel's identity in differential form, without any division by the leading coefficient. -/
theorem SolvesODEOn.abel (hf : SolvesODEOn U A B C f) (hg : SolvesODEOn U A B C g)
    {z : ℂ} (hz : z ∈ U) :
    A z * deriv (odeWronskian f g) z + B z * odeWronskian f g z = 0 := by
  have df := (hf.1 z hz).differentiableAt.hasDerivAt
  have dg := (hg.1 z hz).differentiableAt.hasDerivAt
  have ddf := (hf.1 z hz).deriv.differentiableAt.hasDerivAt
  have ddg := (hg.1 z hz).deriv.differentiableAt.hasDerivAt
  unfold odeWronskian
  rw [((ddg.fun_mul df).fun_sub (dg.fun_mul ddf)).deriv]
  linear_combination f z * hg.2 z hz - g z * hf.2 z hz

/-- An independent analytic pair has nonzero Wronskian at some point of the domain. -/
theorem exists_wronskian_ne_zero (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : ∀ a b : ℂ, (∀ z ∈ U, a * f z + b * g z = 0) → a = 0 ∧ b = 0) :
    ∃ z ∈ U, odeWronskian f g z ≠ 0 := by
  have hne : ∃ z ∈ U, f z ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hfg 1 0 (by simpa using h)).1
  by_contra! hw
  obtain ⟨a, ha⟩ := proportional_of_wronskian_zero hU hc hf hg hne hw
  exact one_ne_zero (hfg (-a) 1 (fun z hz ↦ by simp [ha z hz])).2

private theorem wronskians_proportional (hU : IsOpen U) (hc : IsPreconnected U)
    (hA : ∀ z ∈ U, A z ≠ 0) (hf : SolvesODEOn U A B C f) (hg : SolvesODEOn U A B C g)
    (hh : SolvesODEOn U A B C h) (hk : SolvesODEOn U A B C k)
    (hne : ∃ z ∈ U, odeWronskian f g z ≠ 0) :
    ∃ a : ℂ, ∀ z ∈ U, odeWronskian h k z = a * odeWronskian f g z := by
  refine proportional_of_wronskian_zero hU hc (analytic_wronskian hf.1 hg.1)
    (analytic_wronskian hh.1 hk.1) hne ?_
  intro z hz
  apply mul_left_cancel₀ (hA z hz)
  rw [mul_zero, odeWronskian]
  linear_combination odeWronskian f g z * hh.abel hk hz - odeWronskian h k z * hf.abel hg hz

/-- Any independent pair spans the analytic solutions. Abel's identity forces the two
Cramer numerators to be constant multiples of their common denominator. -/
theorem ode_span (hU : IsOpen U) (hc : IsPreconnected U) (hA : ∀ z ∈ U, A z ≠ 0)
    (hf : SolvesODEOn U A B C f) (hg : SolvesODEOn U A B C g) (hh : SolvesODEOn U A B C h)
    (hfg : ∀ a b : ℂ, (∀ z ∈ U, a * f z + b * g z = 0) → a = 0 ∧ b = 0) :
    ∃ a b : ℂ, ∀ z ∈ U, h z = a * f z + b * g z := by
  have hne := exists_wronskian_ne_zero hU hc hf.1 hg.1 hfg
  obtain ⟨a, ha⟩ := wronskians_proportional hU hc hA hf hg hh hg hne
  obtain ⟨b, hb⟩ := wronskians_proportional hU hc hA hf hg hf hh hne
  obtain ⟨x, hx, hw⟩ := hne
  have hw' := (analytic_wronskian hf.1 hg.1 x hx).continuousAt.eventually_ne hw
  have he : h =ᶠ[𝓝 x] fun z ↦ a * f z + b * g z := by
    filter_upwards [hU.mem_nhds hx, hw'] with z hz hn
    apply mul_left_cancel₀ hn
    have h₁ := ha z hz
    have h₂ := hb z hz
    unfold odeWronskian at h₁ h₂ ⊢
    linear_combination f z * h₁ + g z * h₂
  have hs : AnalyticOnNhd ℂ (fun z ↦ a * f z + b * g z) U := fun z hz ↦
    (analyticAt_const.fun_mul (hf.1 z hz)).fun_add (analyticAt_const.fun_mul (hg.1 z hz))
  exact ⟨a, b, fun _ hz ↦ hh.1.eqOn_of_preconnected_of_eventuallyEq hs hc hx he hz⟩

/-- Two independent solution pairs differ by a single invertible constant matrix on the
entire domain. Only the nonvanishing of the leading coefficient is needed. -/
theorem ode_change_basis (hU : IsOpen U) (hc : IsPreconnected U) (hA : ∀ z ∈ U, A z ≠ 0)
    (hf : SolvesODEOn U A B C f) (hg : SolvesODEOn U A B C g) (hh : SolvesODEOn U A B C h)
    (hk : SolvesODEOn U A B C k)
    (hfg : ∀ a b : ℂ, (∀ z ∈ U, a * f z + b * g z = 0) → a = 0 ∧ b = 0)
    (hhk : ∀ a b : ℂ, (∀ z ∈ U, a * h z + b * k z = 0) → a = 0 ∧ b = 0) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ (∀ z ∈ U, h z = a * f z + b * g z) ∧
      (∀ z ∈ U, k z = c * f z + d * g z) := by
  obtain ⟨a, b, hab⟩ := ode_span hU hc hA hf hg hh hfg
  obtain ⟨c, d, hcd⟩ := ode_span hU hc hA hf hg hk hfg
  refine ⟨a, b, c, d, ?_, hab, hcd⟩
  intro he
  have hd := (hhk d (-b) (fun z hz ↦ by
    rw [hab z hz, hcd z hz]
    linear_combination f z * he)).1
  have hc' := (hhk c (-a) (fun z hz ↦ by
    rw [hab z hz, hcd z hz]
    linear_combination -g z * he)).1
  exact one_ne_zero (hhk 0 1 (fun z hz ↦ by simp [hcd z hz, hc', hd])).2

end StatMech
