module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second moments of displacements control the first Fourier mode of a perturbed
integer lattice. The displacements need neither independence nor identical laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Finset Real
namespace StatMech.Fourier

def amplitude (N : ℕ) (y : ℕ → ℝ) : ℂ :=
  ((N : ℝ)⁻¹ : ℝ) • ∑ i ∈ range N, Complex.exp (↑(2 * π * y i) * Complex.I)

theorem norm_amplitude_le_one {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    ‖amplitude N y‖ ≤ 1 := by
  rw [amplitude, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (by positivity : (N : ℝ) ≠ 0), le_refl]

theorem amplitude_lower {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    1 - 2 * π ^ 2 * ((N : ℝ)⁻¹ * ∑ i ∈ range N, (y i - i) ^ 2) ≤
      ‖amplitude N y‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have hi (i : ℕ) : 1 - 2 * π ^ 2 * (y i - i) ^ 2 ≤ cos (2 * π * y i) := by
    rw [← cos_sub_nat_mul_two_pi _ i]
    convert one_sub_sq_div_two_le_cos using 1
    ring
  rw [amplitude, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re]
  have h := sum_le_sum (s := range N) (fun i _ ↦ hi i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N : ℝ)⁻¹))
  rw [mul_sub, inv_mul_cancel₀ (by positivity : (N : ℝ) ≠ 0)]
  exact le_of_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite-volume intensity lower bound, uniform in the number of particles. -/
theorem intensity_lower {N : ℕ} (hN : 0 < N) (Y : Ω → ℕ → ℝ)
    (hm : ∀ i, Measurable (fun ω ↦ Y ω i))
    (hi : ∀ i < N, Integrable (fun ω ↦ (Y ω i - i) ^ 2) μ)
    {K : ℝ} (hK : ∀ i < N, ∫ ω, (Y ω i - i) ^ 2 ∂μ ≤ K) :
    max (1 - 2 * π ^ 2 * K) 0 ^ 2 ≤ ∫ ω, ‖amplitude N (Y ω)‖ ^ 2 ∂μ := by
  let D := fun ω ↦ (N : ℝ)⁻¹ * ∑ i ∈ range N, (Y ω i - i) ^ 2
  have hsum (i : ℕ) (hi' : i ∈ range N) := hi i (mem_range.mp hi')
  have hD : Integrable D μ := (integrable_finsetSum _ hsum).const_mul _
  have hmean : ∫ ω, D ω ∂μ ≤ K := by
    unfold D
    rw [integral_const_mul, integral_finsetSum _ hsum]
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := range N) (fun i hi' ↦ hK i (mem_range.mp hi'))) (by positivity)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (N : ℝ) ≠ 0), one_mul]
  have hA : Integrable (fun ω ↦ ‖amplitude N (Y ω)‖ ^ 2) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun ω ↦ ?_)
    · unfold amplitude
      fun_prop
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (norm_amplitude_le_one hN _)
  rcases le_total (1 - 2 * π ^ 2 * K) 0 with ht | ht
  · rw [max_eq_right ht, zero_pow (by decide : 2 ≠ 0)]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [max_eq_left ht]
  let t := 1 - 2 * π ^ 2 * K
  -- The tangent at t bounds the square below, even for negative sample lower bounds.
  have hl (ω : Ω) : 2 * t * (1 - 2 * π ^ 2 * D ω) - t ^ 2 ≤ ‖amplitude N (Y ω)‖ ^ 2 := by
    have hb : 1 - 2 * π ^ 2 * D ω ≤ ‖amplitude N (Y ω)‖ := amplitude_lower hN _
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ t from ht),
      sq_nonneg (‖amplitude N (Y ω)‖ - t)]
  have hg : Integrable (fun x ↦ 1 - 2 * π ^ 2 * D x) μ :=
    (integrable_const (1 : ℝ)).sub (hD.const_mul (2 * π ^ 2))
  have h := integral_mono ((hg.const_mul (2 * t)).sub (integrable_const (t ^ 2))) hA hl
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
    integral_sub (integrable_const _) (hD.const_mul _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hle : t ≤ 1 - 2 * π ^ 2 * ∫ ω, D ω ∂μ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hmean (by positivity)) _
  refine le_trans ?_ h
  change t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ t from ht)]

end StatMech.Fourier
