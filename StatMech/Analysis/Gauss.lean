module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Gauss's differential equation on the unit disk, including terminating series. -/
@[expose] public section
noncomputable section
open FormalMultilinearSeries
namespace StatMech

variable {a b c z : ℂ}

/-- The ordinary series may terminate, so its radius need not be exactly one. -/
theorem one_le_gauss_radius (a b c : ℂ) :
    1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ n : ℕ, (n : ℂ) = -a
  · obtain ⟨n, hn⟩ := ha
    rw [show a = -(n : ℂ) by rw [hn, neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ n : ℕ, (n : ℂ) = -b
  · obtain ⟨n, hn⟩ := hb
    rw [show b = -(n : ℂ) by rw [hn, neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  by_cases hc : ∃ n : ℕ, (n : ℂ) = -c
  · obtain ⟨n, hn⟩ := hc
    rw [show c = -(n : ℂ) by rw [hn, neg_neg], ordinaryHypergeometric_radius_top_of_neg_nat₃]
    exact le_top
  exact (ordinaryHypergeometricSeries_radius_eq_one ℂ a b c
    (fun n ↦ ⟨fun h ↦ ha ⟨n, h⟩, fun h ↦ hb ⟨n, h⟩, fun h ↦ hc ⟨n, h⟩⟩)).ge

private theorem gauss_series (a b c : ℂ) :
    HasFPowerSeriesOnBall (ordinaryHypergeometric a b c : ℂ → ℂ)
      (ordinaryHypergeometricSeries ℂ a b c) 0 1 :=
  ((ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (one_le_gauss_radius a b c))).mono zero_lt_one (one_le_gauss_radius a b c)

private theorem gauss_ball (hz : ‖z‖ < 1) : z ∈ Metric.eball (0 : ℂ) 1 := by
  rwa [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]

theorem gauss_analyticAt (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) z :=
  (gauss_series a b c).analyticAt_of_mem (gauss_ball hz)

/-- The cross-multiplied recursion, valid even for terminating upper parameters. -/
theorem gauss_recurrence (hc : ∀ n : ℕ, (n : ℂ) ≠ -c) (n : ℕ) :
    (n + 1 : ℂ) * (c + n) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  have h₁ : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h₂ : c + (n : ℂ) ≠ 0 := by
    rw [add_comm]
    exact fun h ↦ hc n (eq_neg_of_add_eq_zero_left h)
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ascPochhammer_succ_eval, mul_inv_rev]
  field_simp

private def scalarDerivative (p : FormalMultilinearSeries ℂ ℂ ℂ) :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries p.derivSeries

private theorem scalarDerivative_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (scalarDerivative p).coeff n = (n + 1 : ℂ) * p.coeff (n + 1) := by
  change p.derivSeries.coeff n 1 = _
  rw [derivSeries_coeff_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

variable {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}

private theorem scalarDerivative_ball (h : HasFPowerSeriesOnBall f p 0 1) :
    HasFPowerSeriesOnBall (deriv f) (scalarDerivative p) 0 1 :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall h.fderiv

private theorem scalarSum (h : HasFPowerSeriesOnBall f p 0 1) (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ z ^ n * p.coeff n) (f z) := by
  simpa only [zero_add, apply_eq_pow_smul_coeff, smul_eq_mul] using h.hasSum (gauss_ball hz)

private theorem eulerSum (h : HasFPowerSeriesOnBall f p 0 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n * n * p.coeff n) (z * deriv f z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  refine ((scalarSum (scalarDerivative_ball h) hz).mul_left z).congr_fun fun n ↦ ?_
  rw [scalarDerivative_coeff, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem secondSum (h : HasFPowerSeriesOnBall f p 0 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n * n * (n - 1 : ℂ) * p.coeff n) (z * (z * deriv (deriv f) z)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  refine ((eulerSum (scalarDerivative_ball h) hz).mul_left z).congr_fun fun n ↦ ?_
  rw [scalarDerivative_coeff, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The recursion identifies the sums for the two halves of Gauss's equation.
There is no division by the variable, so this includes the center. -/
theorem gauss_from_series (h : HasFPowerSeriesOnBall f p 0 1)
    (hr : ∀ n : ℕ, (n + 1 : ℂ) * (c + n) * p.coeff (n + 1) =
      (a + n) * (b + n) * p.coeff n) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv f) z + (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0 := by
  have hd := scalarDerivative_ball h
  have hl := (eulerSum hd hz).add ((scalarSum hd hz).mul_left c)
  have hrhs := ((secondSum h hz).add ((eulerSum h hz).mul_left (a + b + 1))).add
    ((scalarSum h hz).mul_left (a * b))
  have he : z * deriv (deriv f) z + c * deriv f z =
      z * (z * deriv (deriv f) z) + (a + b + 1) * (z * deriv f z) + a * b * f z := by
    refine hl.unique (hrhs.congr_fun fun n ↦ ?_)
    rw [scalarDerivative_coeff]
    calc
      _ = z ^ n * ((n + 1 : ℂ) * (c + n) * p.coeff (n + 1)) := by ring
      _ = _ := by rw [hr]; ring
  linear_combination he

/-- The ordinary hypergeometric function satisfies the Gauss differential equation
on the open unit disk whenever the lower parameter is not a nonpositive integer. -/
theorem gauss_ode (hc : ∀ n : ℕ, (n : ℂ) ≠ -c) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometric a b c : ℂ → ℂ)) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c : ℂ → ℂ) z -
      a * b * ordinaryHypergeometric a b c z = 0 := by
  refine gauss_from_series (gauss_series a b c) (fun n ↦ ?_) hz
  simpa only [ordinaryHypergeometricSeries, coeff_ofScalars] using
    (gauss_recurrence (a := a) (b := b) hc n)

private theorem cpowEuler (r : ℂ) (hs : z ∈ Complex.slitPlane) :
    z * (r * z ^ (r - 1)) = r * z ^ r := by
  have h := Complex.slitPlane_ne_zero hs
  rw [Complex.cpow_sub _ _ h, Complex.cpow_one]
  field_simp

private theorem cpow_product_second (r : ℂ) (hs : z ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f z) :
    deriv (deriv (fun x ↦ x ^ r * f x)) z =
      r * ((r - 1) * z ^ (r - 1 - 1)) * f z +
      r * z ^ (r - 1) * deriv f z +
      (r * z ^ (r - 1) * deriv f z + z ^ r * deriv (deriv f) z) := by
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := r) hs).hasDerivAt
  have hq := (Complex.hasStrictDerivAt_cpow_const (c := r - 1) hs).hasDerivAt.const_mul r
  have hd := hf.differentiableAt.hasDerivAt
  have h₂ := (hq.mul hd).add (hp.mul hf.deriv.differentiableAt.hasDerivAt)
  refine (h₂.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs, hf.eventually_analyticAt] with w hw hfw
  exact (((Complex.hasStrictDerivAt_cpow_const (c := r) hw).hasDerivAt).mul
    hfw.differentiableAt.hasDerivAt).deriv

/-- The local exponent shift at zero transports the differential equation,
irrespective of which solution of the shifted equation is used. -/
theorem gauss_shift (hs : z ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f z)
    (he : z * (1 - z) * deriv (deriv f) z +
      (2 - c - (a + 1 - c + (b + 1 - c) + 1) * z) * deriv f z -
      (a + 1 - c) * (b + 1 - c) * f z = 0) :
    z * (1 - z) * deriv (deriv (fun x ↦ x ^ (1 - c) * f x)) z +
      (c - (a + b + 1) * z) * deriv (fun x ↦ x ^ (1 - c) * f x) z -
      a * b * (z ^ (1 - c) * f z) = 0 := by
  have hd : deriv (fun x ↦ x ^ (1 - c) * f x) z =
      (1 - c) * z ^ (1 - c - 1) * f z + z ^ (1 - c) * deriv f z :=
    (((Complex.hasStrictDerivAt_cpow_const (c := 1 - c) hs).hasDerivAt).mul
      hf.differentiableAt.hasDerivAt).deriv
  rw [cpow_product_second _ hs hf, hd]
  linear_combination z ^ (1 - c) * he +
    (1 - z) * (1 - c) * f z * cpowEuler (1 - c - 1) hs +
    (2 * (1 - z) * deriv f z - (a + b + 1 - c) * f z) * cpowEuler (1 - c) hs

/-- The upper parameters can be listed in the opposite order in the shifted channel. -/
theorem gauss_shift_swap (hs : z ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f z)
    (he : z * (1 - z) * deriv (deriv f) z +
      (2 - c - (b + 1 - c + (a + 1 - c) + 1) * z) * deriv f z -
      (b + 1 - c) * (a + 1 - c) * f z = 0) :
    z * (1 - z) * deriv (deriv (fun x ↦ x ^ (1 - c) * f x)) z +
      (c - (a + b + 1) * z) * deriv (fun x ↦ x ^ (1 - c) * f x) z -
      a * b * (z ^ (1 - c) * f z) = 0 := by
  apply gauss_shift hs hf
  rw [add_comm (a + 1 - c) (b + 1 - c), mul_comm (a + 1 - c) (b + 1 - c)]
  exact he

/-- The power-shifted Gauss solution on the principal slit disk. -/
def gaussSecond (a b c z : ℂ) : ℂ :=
  z ^ (1 - c) * ordinaryHypergeometric (a + 1 - c) (b + 1 - c) (2 - c) z

/-- The shifted formula solves the same equation even when the exponents coincide. -/
theorem gaussSecond_ode (hc : ∀ n : ℕ, (n : ℂ) ≠ -(2 - c)) (hz : ‖z‖ < 1)
    (hs : z ∈ Complex.slitPlane) :
    z * (1 - z) * deriv (deriv (gaussSecond a b c)) z +
      (c - (a + b + 1) * z) * deriv (gaussSecond a b c) z - a * b * gaussSecond a b c z = 0 :=
  gauss_shift (a := a) (b := b) (c := c)
    (f := ordinaryHypergeometric (a + 1 - c) (b + 1 - c) (2 - c))
    hs (gauss_analyticAt hz) (gauss_ode hc hz)

open Filter Topology

/-- Two normalized analytic germs acquire a nonzero Wronskian when one is
multiplied by a nontrivial power, on a sufficiently small principal slit disk. -/
theorem cpow_wronskian_ne_zero {g : ℂ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Complex.slitPlane →
      f z * deriv (fun x ↦ x ^ r * g x) z - deriv f z * (z ^ r * g z) ≠ 0 := by
  let W (z : ℂ) := f z * (r * g z + z * deriv g z) - z * deriv f z * g z
  have hw : W 0 ≠ 0 := by simpa [W, hf₀, hg₀] using hr
  have hwc : ContinuousAt W 0 := by
    have h₁ := hf.continuousAt
    have h₂ := hg.continuousAt
    have h₃ := hf.deriv.continuousAt
    have h₄ := hg.deriv.continuousAt
    unfold W
    fun_prop
  filter_upwards [hwc.eventually_ne hw, hg.eventually_analyticAt] with z hW hgz
  intro hs hzero
  have hp : z ^ r ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hs))
  apply (mul_ne_zero hp hW)
  have hd : deriv (fun x ↦ x ^ r * g x) z =
      r * z ^ (r - 1) * g z + z ^ r * deriv g z :=
    (((Complex.hasStrictDerivAt_cpow_const (c := r) hs).hasDerivAt).mul
      hgz.differentiableAt.hasDerivAt).deriv
  rw [hd] at hzero
  unfold W
  linear_combination z * hzero - f z * g z * cpowEuler r hs

/-- The two explicit branches have nonzero Wronskian near zero for distinct exponents.
For the two ODE theorems, both lower parameters must avoid the exceptional integers. -/
theorem gauss_wronskian_ne_zero (a b : ℂ) (hc : c ≠ 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Complex.slitPlane →
      ordinaryHypergeometric a b c z * deriv (gaussSecond a b c) z -
      deriv (ordinaryHypergeometric a b c : ℂ → ℂ) z * gaussSecond a b c z ≠ 0 :=
  cpow_wronskian_ne_zero (f := ordinaryHypergeometric a b c)
    (g := ordinaryHypergeometric (a + 1 - c) (b + 1 - c) (2 - c))
    (sub_ne_zero.mpr hc.symm) (gauss_analyticAt (by simp)) (gauss_analyticAt (by simp))
    (ordinaryHypergeometric_zero ..) (ordinaryHypergeometric_zero ..)

end StatMech
