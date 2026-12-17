module

public import StatMech.Analysis.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-! Uniqueness of the normalized analytic Gauss solution at zero. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech

variable {a b c : ℂ} {f : ℂ → ℂ}

private theorem euler_factor {g : ℂ → ℂ} {n : ℕ} (hg : AnalyticAt ℂ g 0)
    (h : f =ᶠ[𝓝 0] fun z ↦ z ^ n * g z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv f z = z ^ n * (n * g z + z * deriv g z) := by
  filter_upwards [h.deriv, hg.eventually_analyticAt] with z hz hgz
  rw [hz, ((hasDerivAt_pow n z).fun_mul hgz.differentiableAt.hasDerivAt).deriv]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

private theorem gauss_zero_germ (hc : ∀ n : ℕ, (n : ℂ) ≠ -c)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (ho : ∀ᶠ z in 𝓝 (0 : ℂ), z * (1 - z) * deriv (deriv f) z +
      (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  by_contra h
  obtain ⟨n, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  simp only [sub_zero, smul_eq_mul] at he
  cases n with
  | zero => exact hg0 (by simpa [h0, eq_comm] using he.self_of_nhds)
  | succ n =>
    have heq : f =ᶠ[𝓝 0] fun z ↦ z ^ (n + 1) * g z := he
    -- A zero of order n + 1 leaves a derivative of order n.
    let v (z : ℂ) := (n + 1 : ℂ) * g z + z * deriv g z
    have hv : AnalyticAt ℂ v 0 :=
      (analyticAt_const.fun_mul hg).fun_add (analyticAt_id.fun_mul hg.deriv)
    have hv0 : v 0 ≠ 0 := by
      simpa [v] using mul_ne_zero (Nat.cast_add_one_ne_zero (R := ℂ) n) hg0
    have hd : deriv f =ᶠ[𝓝 0] fun z ↦ z ^ n * v z := by
      filter_upwards [heq.deriv, hg.eventually_analyticAt] with z hz hgz
      rw [hz, ((hasDerivAt_pow (n + 1) z).fun_mul hgz.differentiableAt.hasDerivAt).deriv]
      simp only [v, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    -- Remove the common factor z ^ n. The remaining value at zero is (n + c) * v 0.
    let R (z : ℂ) := (1 - z) * (n * v z + z * deriv v z) +
      (c - (a + b + 1) * z) * v z - a * b * z * g z
    have hR : ContinuousAt R 0 := by
      have h₁ := hv.continuousAt
      have h₂ := hv.deriv.continuousAt
      have h₃ := hg.continuousAt
      unfold R
      fun_prop
    have hR0 : R 0 ≠ 0 := by
      have hn : (n : ℂ) + c ≠ 0 := fun h ↦ hc n (eq_neg_of_add_eq_zero_left h)
      simpa only [R, sub_zero, zero_mul, mul_zero, add_zero, one_mul, add_mul]
        using mul_ne_zero hn hv0
    have hpow : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ n * R z = 0 := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [ho, heq, hd, euler_factor hv hd] with z hoz hez hdz hddz
      rw [hez, hdz, pow_succ] at hoz
      unfold R
      linear_combination hoz - (1 - z) * hddz
    have hne := (hR.eventually_ne hR0).filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    obtain ⟨z, hz, hzn, hrz⟩ := (hpow.and (eventually_mem_nhdsWithin.and hne)).exists
    exact mul_ne_zero (pow_ne_zero _ (show z ≠ 0 from hzn)) hrz hz

/-- An analytic local solution of Gauss's equation with value one at the center
is the ordinary hypergeometric germ, provided the lower parameter is nonexceptional. -/
theorem gauss_unique (hc : ∀ n : ℕ, (n : ℂ) ≠ -c) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (ho : ∀ᶠ z in 𝓝 (0 : ℂ), z * (1 - z) * deriv (deriv f) z +
      (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = ordinaryHypergeometric a b c z := by
  let g : ℂ → ℂ := ordinaryHypergeometric a b c
  have hg : AnalyticAt ℂ g 0 := gauss_analyticAt (by simp)
  have hd : deriv (fun z ↦ f z - g z) =ᶠ[𝓝 0] fun z ↦ deriv f z - deriv g z := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact (hfz.differentiableAt.hasDerivAt.fun_sub hgz.differentiableAt.hasDerivAt).deriv
  suffices ∀ᶠ z in 𝓝 (0 : ℂ), f z - g z = 0 from this.mono fun _ h ↦ sub_eq_zero.mp h
  refine gauss_zero_germ (a := a) (b := b) hc (hf.fun_sub hg) (by simp [g, h0]) ?_
  filter_upwards [ho, hd, hd.deriv, hf.deriv.eventually_analyticAt,
    hg.deriv.eventually_analyticAt, Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with
      z hoz hdz hddz hfz hgz hz
  have hgode := gauss_ode (a := a) (b := b) hc (z := z)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  rw [hddz, hdz, (hfz.differentiableAt.hasDerivAt.fun_sub hgz.differentiableAt.hasDerivAt).deriv]
  unfold g
  linear_combination hoz - hgode

end StatMech
