module

public import StatMech.Analysis.Gauss
public import StatMech.Analysis.Quadratic
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuation of Gauss's series with lower parameter twice the second upper
parameter to the plane cut along the real ray from one to infinity. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech

variable {a b z : ℂ}

/-- The principal square root followed by the Cayley transform, with the origin fixed. -/
def slitCoord (z : ℂ) : ℂ := (1 - (1 - z).sqrt) / (1 + (1 - z).sqrt)

@[simp] theorem slitCoord_zero : slitCoord 0 = 0 := by simp [slitCoord]

private theorem re_sqrt_pos (hz : z ∈ Complex.slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Real.sqrt_pos]
  apply div_pos _ zero_lt_two
  rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) hr
  · linarith [Complex.abs_re_lt_norm.mpr hi, neg_le_abs z.re]

private theorem cayley_lt (hz : 0 < z.re) : ‖1 - z‖ < ‖1 + z‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h₁ := Complex.sq_norm_sub_sq_im (1 - z)
  have h₂ := Complex.sq_norm_sub_sq_im (1 + z)
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.add_re,
    Complex.one_re] at h₁ h₂
  linarith

/-- The transformed variable stays strictly inside the disk even far from the origin. -/
theorem norm_slitCoord_lt_one (hz : 1 - z ∈ Complex.slitPlane) : ‖slitCoord z‖ < 1 := by
  have h := cayley_lt (re_sqrt_pos hz)
  rwa [slitCoord, norm_div, div_lt_one ((norm_nonneg _).trans_lt h)]

private theorem slitCoord_denom (hz : 1 - z ∈ Complex.slitPlane) : 1 + (1 - z).sqrt ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (cayley_lt (re_sqrt_pos hz)))

/-- The coordinate is holomorphic on the cut plane. -/
theorem slitCoord_analyticAt (hz : 1 - z ∈ Complex.slitPlane) : AnalyticAt ℂ slitCoord z := by
  have h : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) z := by fun_prop
  have hs := h.cpow (analyticAt_const (v := (2⁻¹ : ℂ))) hz
  exact (analyticAt_const.fun_sub hs).fun_div (analyticAt_const.fun_add hs) (slitCoord_denom hz)

/-- Inversion by the rational map used in the quadratic transformation. -/
theorem slitCoord_inverse (hz : 1 - z ∈ Complex.slitPlane) :
    4 * slitCoord z / (1 + slitCoord z) ^ 2 = z := by
  have hd := slitCoord_denom hz
  have h : 1 + slitCoord z = 2 / (1 + (1 - z).sqrt) := by
    rw [slitCoord]
    field_simp
    ring
  rw [h, slitCoord]
  calc
    _ = 1 - (1 - z).sqrt ^ 2 := by field_simp; ring
    _ = z := by simp [Complex.sqrt]

/-- A single principal branch, evaluated by an absolutely convergent series on the cut plane. -/
def slitGauss (a b z : ℂ) : ℂ :=
  (1 + slitCoord z) ^ (2 * a) *
    ordinaryHypergeometric a (a - b + 1 / 2) (b + 1 / 2) (slitCoord z ^ 2)

/-- Both the principal power and the inner Gauss series are analytic on this branch. -/
theorem slitGauss_analyticAt (hz : 1 - z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (slitGauss a b) z := by
  have ht := slitCoord_analyticAt hz
  have hn := norm_slitCoord_lt_one hz
  have hs := Complex.mem_slitPlane_of_norm_lt_one hn
  have h₂ : ‖slitCoord z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have hp : AnalyticAt ℂ (fun x ↦ 1 + slitCoord x) z := analyticAt_const.fun_add ht
  exact (hp.cpow analyticAt_const hs).mul
    ((gauss_analyticAt (a := a) (b := a - b + 1 / 2) (c := b + 1 / 2) h₂).comp
      (f := fun x ↦ slitCoord x ^ 2) (by fun_prop))

/-- Agreement of the quadratic continuation with the original series on the entire unit disk. -/
theorem slitGauss_eq (hc : ∀ n : ℕ, (n : ℂ) ≠ -(2 * b))
    (hd : ∀ n : ℕ, (n : ℂ) ≠ -(b + 1 / 2)) (hz : ‖z‖ < 1) :
    slitGauss a b z = ordinaryHypergeometric a b (2 * b) z := by
  let U := Metric.ball (0 : ℂ) 1
  have hU : ∀ x ∈ U, ‖x‖ < 1 := fun x hx ↦ by simpa [U, Metric.mem_ball] using hx
  have hs : ∀ x ∈ U, 1 - x ∈ Complex.slitPlane := by
    intro x hx
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hU x hx)
  have hl : AnalyticOnNhd ℂ (slitGauss a b) U := fun x hx ↦ slitGauss_analyticAt (hs x hx)
  have hr : AnalyticOnNhd ℂ (ordinaryHypergeometric a b (2 * b) : ℂ → ℂ) U :=
    fun x hx ↦ gauss_analyticAt (hU x hx)
  have h₀ : (0 : ℂ) ∈ U := Metric.mem_ball_self zero_lt_one
  have ht : Tendsto slitCoord (𝓝 0) (𝓝 0) := by
    simpa using (slitCoord_analyticAt (hs 0 h₀)).continuousAt.tendsto
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr (convex_ball _ _).isPreconnected h₀ ?_
    (by simpa [U, Metric.mem_ball] using hz)
  filter_upwards [ht.eventually (gauss_quadratic (a := a) hc hd),
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx hx'
  rw [slitCoord_inverse (hs x hx')] at hx
  exact hx.symm

end StatMech
