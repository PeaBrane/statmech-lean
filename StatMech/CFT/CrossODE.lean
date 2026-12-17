module

public import StatMech.CFT.FourSpin
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
On the intersection of the unit disks centered at zero and one, the vacuum and energy
charts and the reflected spin and parafermion charts solve one scalar differential
equation. Its leading coefficient does not vanish there.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.FourSpin
open Channel

/-- The normalized block on the principal sheet of the cross-ratio plane. -/
def chart (q : Channel) (z : ℂ) := z ^ ((order q : ℂ) / 15) * residual q z

theorem chart_eq_branch (q : Channel) (z : ℂ) :
    chart q z = branch q (z ^ (1 / 15 : ℂ)) := by
  have h : (z ^ (1 / 15 : ℂ)) ^ 15 = z := by simp
  rw [chart, branch, h, ← Complex.cpow_mul_int, show (1 / 15 : ℂ) * order q =
    (order q : ℂ) / 15 by ring]

theorem slit_of_norm_sub {z : ℂ} (hw : ‖1 - z‖ < 1) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simpa using sub_pos.mpr ((Complex.re_le_norm (1 - z)).trans_lt hw)

theorem analytic_chart (q : Channel) {z : ℂ} (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    AnalyticAt ℂ (chart q) z :=
  (analyticAt_id.cpow (analyticAt_const (v := (order q : ℂ) / 15)) (slit_of_norm_sub hw)).mul
    (analytic_residual q hz)

def crossA (z : ℂ) := (z * (1 - z)) ^ 2

def crossB (z : ℂ) := z * (1 - z) * ((13 - 21 * z) / 15)

def crossC (_ : ℂ) : ℂ := 8 / 225

theorem crossA_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) : crossA z ≠ 0 := by
  exact pow_ne_zero _ (mul_ne_zero (Complex.slitPlane_ne_zero (slit_of_norm_sub hw))
    (Complex.slitPlane_ne_zero (slit_of_norm_sub (by simpa using hz))))

private theorem cpowEuler {z : ℂ} (r : ℂ) (hs : z ∈ Complex.slitPlane) :
    z * (r * z ^ (r - 1)) = r * z ^ r := by
  have h := Complex.slitPlane_ne_zero hs
  rw [Complex.cpow_sub _ _ h, Complex.cpow_one]
  field_simp

private theorem prefactor_deriv {z : ℂ} (r s : ℂ)
    (hz : z ∈ Complex.slitPlane) (hw : 1 - z ∈ Complex.slitPlane) :
    z * (1 - z) * deriv (fun x : ℂ ↦ x ^ r * (1 - x) ^ s) z =
      (r * (1 - z) - s * z) * (z ^ r * (1 - z) ^ s) := by
  have hr := (Complex.hasStrictDerivAt_cpow_const (c := r) hz).hasDerivAt
  have hs := (Complex.hasStrictDerivAt_cpow_const (c := s) hw).hasDerivAt.comp_const_sub 1 z
  rw [(hr.fun_mul hs).deriv]
  linear_combination (1 - z) * (1 - z) ^ s * cpowEuler r hz - z * z ^ r * cpowEuler s hw

private theorem mul_second {z : ℂ} {g f : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f z) :
    deriv (deriv (g * f)) z =
      (deriv (deriv g) z * f z + deriv g z * deriv f z) +
      (deriv g z * deriv f z + g z * deriv (deriv f) z) := by
  have h := (hg.deriv.differentiableAt.hasDerivAt.mul hf.differentiableAt.hasDerivAt).add
    (hg.differentiableAt.hasDerivAt.mul hf.deriv.differentiableAt.hasDerivAt)
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hg.eventually_analyticAt, hf.eventually_analyticAt] with w hgw hfw
  exact (hgw.differentiableAt.hasDerivAt.mul hfw.differentiableAt.hasDerivAt).deriv

/-- Conjugate a second-order scalar equation by a factor with polynomial logarithmic
derivative after clearing the leading coefficient. -/
private theorem transport {z G H D' p' : ℂ} {D p g f : ℂ → ℂ}
    (hD : HasDerivAt D D' z) (hp : HasDerivAt p p' z)
    (hg : AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f z)
    (hl : ∀ᶠ x in 𝓝 z, D x * deriv g x = p x * g x)
    (he : D z * deriv (deriv f) z + G * deriv f z - H * f z = 0) :
    D z ^ 2 * deriv (deriv (g * f)) z + D z * (G - 2 * p z) * deriv (g * f) z -
      (H * D z + p' * D z - p z * D' + p z * (G - p z)) * (g * f) z = 0 := by
  have hl' := (hD.mul hg.deriv.differentiableAt.hasDerivAt).unique
    ((hp.mul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq hl)
  rw [mul_second hg hf, (hg.differentiableAt.hasDerivAt.mul hf.differentiableAt.hasDerivAt).deriv,
    Pi.mul_apply]
  linear_combination D z * g z * he + D z * f z * hl' +
    (2 * D z * deriv f z + (G - p z - D') * f z) * hl.self_of_nhds

/-- Conjugation by the two principal powers in a Gauss chart. No division by the
solution, and hence no nonvanishing assumption on it, is needed. -/
theorem cpow_gauss_ode {z G H : ℂ} (r s : ℂ) {f : ℂ → ℂ}
    (hz : z ∈ Complex.slitPlane) (hw : 1 - z ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f z)
    (he : z * (1 - z) * deriv (deriv f) z + G * deriv f z - H * f z = 0) :
    let D := z * (1 - z)
    let p := r * (1 - z) - s * z
    let F := fun x : ℂ ↦ x ^ r * ((1 - x) ^ s * f x)
    D ^ 2 * deriv (deriv F) z + D * (G - 2 * p) * deriv F z -
      (H * D + (-r - s) * D - p * (1 - 2 * z) + p * (G - p)) * F z = 0 := by
  let g := fun x : ℂ ↦ x ^ r * (1 - x) ^ s
  have ht : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) z := by fun_prop
  have hg : AnalyticAt ℂ g z :=
    (analyticAt_id.cpow (analyticAt_const (v := r)) hz).mul
      (ht.cpow (analyticAt_const (v := s)) hw)
  have hd : HasDerivAt (fun x : ℂ ↦ x * (1 - x)) (1 - 2 * z) z := by
    convert (hasDerivAt_id' z).fun_mul ((hasDerivAt_id' z).const_sub 1) using 1
    ring
  have hp : HasDerivAt (fun x : ℂ ↦ r * (1 - x) - s * x) (-r - s) z := by
    convert (((hasDerivAt_id' z).const_sub 1).const_mul r).sub
      ((hasDerivAt_id' z).const_mul s) using 1
    ring
  have hF : (fun x : ℂ ↦ x ^ r * ((1 - x) ^ s * f x)) = g * f :=
    funext fun x ↦ (mul_assoc _ _ _).symm
  dsimp only
  rw [hF, ← mul_assoc (z ^ r) ((1 - z) ^ s)]
  refine transport hd hp hg hf ?_ he
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz,
    ht.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hw)] with x hx hy
  exact prefactor_deriv r s hx hy

private def initial : Channel → ℂ
  | vacuum | energy => 13
  | spin | parafermion => 8

private theorem chart_coefficients (q : Channel) (z : ℂ) :
    let D := z * (1 - z)
    let G := c q - (a q + b q + 1) * z
    let r := (order q : ℂ) / 15
    let s := exponent q
    let p := r * (1 - z) - s * z
    G - 2 * p = (initial q - 21 * z) / 15 ∧
      a q * b q * D + (-r - s) * D - p * (1 - 2 * z) + p * (G - p) = crossC z := by
  cases q <;> constructor <;>
    norm_num [order, index, scaledWeight, a, b, c, exponent, initial, crossC] <;> ring

private theorem chart_local_ode (q : Channel) {z : ℂ} (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    crossA z * deriv (deriv (chart q)) z +
      z * (1 - z) * ((initial q - 21 * z) / 15) * deriv (chart q) z -
      crossC z * chart q z = 0 := by
  have he := cpow_gauss_ode ((order q : ℂ) / 15) (exponent q)
    (slit_of_norm_sub hw) (slit_of_norm_sub (by simpa using hz)) (analytic_gauss q hz) (ode q hz)
  dsimp only at he
  rw [(chart_coefficients q z).1, (chart_coefficients q z).2] at he
  exact he

/-- The two neutral channels solve the common equation in the original coordinate. -/
theorem chart_ode {q : Channel} (hq : q = vacuum ∨ q = energy) {z : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    crossA z * deriv (deriv (chart q)) z + crossB z * deriv (chart q) z -
      crossC z * chart q z = 0 := by
  rcases hq with rfl | rfl <;> exact chart_local_ode _ hz hw

/-- The charged channels solve the same equation after swapping zero and one. -/
theorem chart_reflect_ode {q : Channel} (hq : q = spin ∨ q = parafermion) {z : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    crossA z * deriv (deriv (fun w ↦ chart q (1 - w))) z +
      crossB z * deriv (fun w ↦ chart q (1 - w)) z - crossC z * chart q (1 - z) = 0 := by
  have hi : initial q = 8 := by rcases hq with rfl | rfl <;> rfl
  have he := chart_local_ode q hw (by simpa using hz)
  have hd : deriv (fun w ↦ chart q (1 - w)) = -(fun w ↦ deriv (chart q) (1 - w)) :=
    funext (deriv_comp_const_sub (chart q) 1)
  rw [hd, deriv.neg, deriv_comp_const_sub, neg_neg, Pi.neg_apply]
  rw [hi] at he
  unfold crossA crossB crossC at *
  linear_combination he

end StatMech.ThreeState.FourSpin
