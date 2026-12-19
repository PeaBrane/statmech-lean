module

public import StatMech.CFT.RadialGap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Rotation weights at the thermal floor

The Gram kernel in §3 of the three-state paper (`rad:weightkernel`) can be tested
on just three points. Center the vectors at zero and use Cauchy–Schwarz at a real
radius and its quarter-turn. The first derivatives in the squared radius recover
the two angular bounds. No differentiability of the vector family is required.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.RadialGap.ThermalHarmonic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Complex

def kernel (j : ℤ) (z : ℂ) : ℂ :=
  (1 - z) ^ (-(4 / 5 : ℂ) - j) * (1 - conj z) ^ (-(4 / 5 : ℂ) + j)

def HasKernel (j : ℤ) (v : ℂ → H) : Prop :=
  ∀ p q : ℂ, ‖p‖ < 1 → ‖q‖ < 1 → ⟪v p, v q⟫_ℂ = kernel j (conj p * q)

def HasWeight (R : ℝ → H →L[ℂ] H) (j : ℤ) (x : H) : Prop :=
  ∀ θ, R θ x = exp ((j : ℂ) * θ * I) • x

@[simp] theorem kernel_zero (j : ℤ) : kernel j 0 = 1 := by simp [kernel]

private theorem polar_phase {w : ℂ} (hw : w ≠ 0) :
    exp (((w ^ 2)⁻¹).arg * I) = conj w / w := by
  have h := norm_mul_exp_arg_mul_I ((w ^ 2)⁻¹)
  rw [norm_inv, norm_pow, ofReal_inv, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self] at h
  have hc := (map_ne_zero (starRingEnd ℂ)).mpr hw
  field_simp at h ⊢
  exact h

/-- Convert the rotation phase of the derivative of the composed disk map
to a product of principal powers. Integrality removes the branch ambiguity. -/
theorem polar_eq_kernel (j : ℤ) (z : ℂ) (hz : ‖z‖ < 1) :
    ((‖1 - z‖ ^ (-8/5 : ℝ) : ℝ) : ℂ) *
      exp ((j : ℂ) * (((1 - z) ^ 2)⁻¹).arg * I) = kernel j z := by
  have hs : 1 - z ∈ slitPlane := by
    left
    rw [sub_re, one_re]
    exact sub_pos.mpr ((re_le_norm z).trans_lt hz)
  have hw := (mem_slitPlane_iff_arg.mp hs).2
  have hc : conj (1 - z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw
  have hsum : log (1 - z) + log (conj (1 - z)) = 2 * (Real.log ‖1 - z‖ : ℂ) := by
    rw [log_conj _ (slitPlane_arg_ne_pi hs)]
    apply Complex.ext <;> simp [Complex.log_re]
    ring
  have hex (u v : ℂ) :
      u * (-(4 / 5 : ℂ) - j) + v * (-(4 / 5 : ℂ) + j) =
      (u + v) * (-(4 / 5)) + j * (v - u) := by ring
  rw [kernel, (show 1 - conj z = conj (1 - z) by simp),
    cpow_def_of_ne_zero hw, cpow_def_of_ne_zero hc, ← exp_add (log _ * _), hex, hsum,
    exp_add, exp_int_mul, exp_sub, exp_log hc, exp_log hw,
    mul_assoc (j : ℂ), exp_int_mul, polar_phase hw, Real.rpow_def_of_pos (norm_pos_iff.mpr hw),
    ofReal_exp]
  push_cast
  congr 2
  ring

private theorem line_slope (j : ℤ) (w : ℂ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (kernel j (t * w) - 1)) (𝓝[>] 0)
      (𝓝 ((4 / 5 + j : ℂ) * w + (4 / 5 - j : ℂ) * conj w)) := by
  have hf (u a : ℂ) : HasDerivAt (fun t : ℂ ↦ (1 - t * u) ^ a) (-a * u) (↑(0 : ℝ) : ℂ) := by
    have hl := ((hasDerivAt_id' (↑(0 : ℝ) : ℂ)).mul_const u).const_sub 1
    simpa only [ofReal_zero, zero_mul, sub_zero, one_cpow, mul_one, one_mul, mul_neg, neg_mul]
      using hl.cpow_const (c := a) (by simp)
  have ht := ((hf w (-(4/5)-j)).mul (hf (conj w) (-(4/5)+j))).comp_ofReal.tendsto_slope_zero_right
  simpa [kernel, neg_add_eq_sub, neg_sub, sub_neg_eq_add, add_comm, neg_add] using ht

private theorem slope_diag (j : ℤ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((kernel j t).re - 1)) (𝓝[>] 0) (𝓝 (8/5 : ℝ)) := by
  have h := (continuous_re.tendsto _).comp (line_slope j 1)
  simp only [Function.comp_def, mul_one, smul_re, sub_re, one_re, smul_eq_mul, map_one] at h
  convert h using 2
  norm_num

private theorem slope_cross (j : ℤ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (kernel j (t * I)).im) (𝓝[>] 0) (𝓝 (2 * j : ℝ)) := by
  have h := (continuous_im.tendsto _).comp (line_slope j I)
  simp only [Function.comp_def, smul_im, sub_im, one_im, sub_zero, smul_eq_mul, conj_I] at h
  convert h using 2
  norm_num
  ring

variable {j : ℤ} {v : ℂ → H}

private theorem centered (h : HasKernel j v) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    ⟪v p - v 0, v q - v 0⟫_ℂ = kernel j (conj p * q) - 1 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h p q hp hq,
    h p 0 hp h0, h 0 q h0 hq, h 0 0 h0 h0]
  simp

private theorem im_bound (x y : H) :
    2 * |(⟪x, y⟫_ℂ).im| ≤ (⟪x, x⟫_ℂ).re + (⟪y, y⟫_ℂ).re := by
  have hi := (abs_im_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
  rw [← RCLike.re_to_complex (x := ⟪x, x⟫_ℂ), ← RCLike.re_to_complex (x := ⟪y, y⟫_ℂ),
    inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Positivity on the points zero, √t and i√t bounds the imaginary part of
the quarter-turn kernel by the centered diagonal. -/
theorem HasKernel.quarter_turn (h : HasKernel j v) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    |(kernel j (t * I)).im| ≤ (kernel j t).re - 1 := by
  let u : ℂ := Real.sqrt t
  have hr : ‖u‖ < 1 := by
    rw [show u = (↑(Real.sqrt t) : ℂ) from rfl, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt ht zero_le_one).mpr (by simpa)
  have hi : ‖u * I‖ < 1 := by simpa using hr
  have hs : conj u * u = (t : ℂ) := by
    rw [show u = (↑(Real.sqrt t) : ℂ) from rfl, conj_ofReal, ← ofReal_mul,
      ← pow_two, Real.sq_sqrt ht]
  have hsi : conj (u * I) * (u * I) = (t : ℂ) := by
    rw [map_mul, conj_I, mul_mul_mul_comm, hs, neg_mul, I_mul_I, neg_neg, mul_one]
  have hxy := im_bound (v u - v 0) (v (u * I) - v 0)
  rw [centered h hr hi, centered h hr hr, centered h hi hi, ← mul_assoc,
    hs, hsi, sub_re, one_re, sub_im, one_im, sub_zero] at hxy
  linarith

/-- The linear terms in the diagonal and quarter-turn kernels are 2a and 2j.
Positivity forces |j| ≤ a, and at a = 4/5 the only integer possibility is zero. -/
theorem HasKernel.spin_zero (h : HasKernel j v) : j = 0 := by
  let d (t : ℝ) := t⁻¹ * ((kernel j t).re - 1)
  let c (t : ℝ) := t⁻¹ * (kernel j (t * I)).im
  refine Spectrum.thermal_spin_zero j (fun t ↦ (d t + c t) / 2) (fun t ↦ (d t - c t) / 2)
    ?_ ?_ ?_
  · convert ((slope_diag j).add (slope_cross j)).div_const 2 using 2
    ring
  · convert ((slope_diag j).sub (slope_cross j)).div_const 2 using 2
    ring
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with t ht hu
    have hp : 0 < t := ht
    have hh := h.quarter_turn hp.le hu
    have hdc : |c t| ≤ d t := by
      unfold c d
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
    obtain ⟨hl, hr⟩ := abs_le.mp hdc
    constructor <;> linarith

/-- Completeness of the angular decomposition is only needed on the floor.
The Gram realization can be supplied independently for each unit weight vector. -/
theorem rotation_fixed (R : ℝ → H →L[ℂ] H) (E : H →L[ℂ] H)
    (hspan : ∀ x, E x ∈ closure (Submodule.span ℂ
      {v | E v = v ∧ ‖v‖ = 1 ∧ ∃ j, HasWeight R j v} : Set H))
    (hk : ∀ j v, E v = v → ‖v‖ = 1 → HasWeight R j v → ∃ f : ℂ → H, HasKernel j f) :
    ∀ θ v, R θ (E v) = E v := by
  intro θ v
  refine ContinuousLinearMap.eqOn_closure_span
    (f := R θ) (g := ContinuousLinearMap.id ℂ H) ?_ (hspan v)
  rintro x ⟨hx, hn, j, hw⟩
  obtain ⟨f, hf⟩ := hk j x hx hn hw
  change R θ x = x
  rw [hw θ, hf.spin_zero]
  simp

end StatMech.RadialGap.ThermalHarmonic
