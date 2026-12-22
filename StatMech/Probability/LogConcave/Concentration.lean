module

public import OAI.Analysis.KLS.Convexity.LogConcavity
public import OAI.Analysis.KLS.Convexity.PrekopaLeindler
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration for densities with positive curvature

A density `a` on `ℝ^n` has curvature `ρ` when `a x * exp (ρ |x|² / 2)` is log-concave. The standard
Gaussian density has curvature one, and multiplying by a log-concave factor keeps the curvature. For
`ρ > 0` every bounded function that is `R`-Lipschitz in the Euclidean distance is sub-Gaussian with
variance proxy `R² / ρ`, whatever the dimension. The proof applies the Prékopa–Leindler inequality
to `a exp (t h)` and `a`, then lets the interpolation parameter tend to zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
open OAI.LeanBlast.KLS (IsLogConcaveFunction)
namespace StatMech.LogConcave

variable {ι : Type*} [Fintype ι] {a h : (ι → ℝ) → ℝ} {ρ R M : ℝ}

/-- The density `a` has curvature `ρ`: it stays log-concave after division by the Gaussian factor
`exp (-ρ |x|² / 2)`. For `ρ = 0` this is log-concavity. -/
def HasCurvature (a : (ι → ℝ) → ℝ) (ρ : ℝ) : Prop :=
  IsLogConcaveFunction fun x ↦ a x * Real.exp (ρ / 2 * ∑ i, x i ^ 2)

theorem HasCurvature.nonneg (hc : HasCurvature a ρ) (x : ι → ℝ) : 0 ≤ a x :=
  nonneg_of_mul_nonneg_left (hc.nonnegative x) (Real.exp_pos _)

private theorem sum_sq_mid (x y : ι → ℝ) (s : ℝ) :
    s * ∑ i, x i ^ 2 + (1 - s) * ∑ i, y i ^ 2 - ∑ i, (s • x + (1 - s) • y) i ^ 2 =
      s * (1 - s) * ∑ i, (x i - y i) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The gain from curvature at an intermediate point. -/
theorem HasCurvature.rpow_le (hc : HasCurvature a ρ) (x y : ι → ℝ) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) :
    a x ^ s * a y ^ (1 - s) ≤ a (s • x + (1 - s) • y) *
      Real.exp (-(ρ / 2 * (s * (1 - s) * ∑ i, (x i - y i) ^ 2))) := by
  have h := IsLogConcaveFunction.rpow_le hc x y h0 h1
  rw [Real.mul_rpow (hc.nonneg x) (Real.exp_pos _).le,
    Real.mul_rpow (hc.nonneg y) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul] at h
  rw [← sum_sq_mid x y s]
  set X := ∑ i, x i ^ 2
  set Y := ∑ i, y i ^ 2
  set Z := ∑ i, (s • x + (1 - s) • y) i ^ 2
  have hp := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(ρ / 2 * X * s + ρ / 2 * Y * (1 - s)))).le
  have e1 : a x ^ s * Real.exp (ρ / 2 * X * s) * (a y ^ (1 - s) * Real.exp (ρ / 2 * Y * (1 - s))) *
      Real.exp (-(ρ / 2 * X * s + ρ / 2 * Y * (1 - s))) = a x ^ s * a y ^ (1 - s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp
  rw [e1, mul_assoc, ← Real.exp_add] at hp
  refine hp.trans_eq ?_
  congr 2
  ring

private theorem young {t r : ℝ} (hρ : 0 < ρ) :
    |t| * |R| * r ≤ ρ / 2 * r ^ 2 + t ^ 2 * R ^ 2 / (2 * ρ) := by
  have h := sq_nonneg (ρ * r - |t| * |R|)
  have e : t ^ 2 * R ^ 2 = (|t| * |R|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  rw [e, ← sub_nonneg]
  have : ρ / 2 * r ^ 2 + (|t| * |R|) ^ 2 / (2 * ρ) - |t| * |R| * r =
      (ρ * r - |t| * |R|) ^ 2 / (2 * ρ) := by
    field_simp
    ring
  rw [this]
  positivity

private theorem pointwise (hc : HasCurvature a ρ) (hρ : 0 < ρ)
    (hl : ∀ x y, |h x - h y| ≤ R * √(∑ i, (x i - y i) ^ 2)) (t : ℝ) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (x y : ι → ℝ) :
    (a x * Real.exp (t * h x)) ^ s * a y ^ (1 - s) ≤
      Real.exp (s * (1 - s) * (t ^ 2 * R ^ 2 / (2 * ρ))) *
        (a (s • x + (1 - s) • y) * Real.exp (s * t * h (s • x + (1 - s) • y))) := by
  set z := s • x + (1 - s) • y with hz
  set r := √(∑ i, (x i - y i) ^ 2)
  have hr : r ^ 2 = ∑ i, (x i - y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hs : 0 < 1 - s := sub_pos.mpr h1
  have hd : √(∑ i, (x i - z i) ^ 2) = (1 - s) * r := by
    have : ∑ i, (x i - z i) ^ 2 = (1 - s) ^ 2 * ∑ i, (x i - y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  have hx : t * (h x - h z) ≤ (1 - s) * (|t| * |R| * r) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hb := (hl x z).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (Real.sqrt_nonneg _))
    rw [hd] at hb
    refine (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans_eq (by ring)
  have he : s * (t * h x) ≤ s * t * h z + s * (1 - s) * (|t| * |R| * r) := by
    have := mul_le_mul_of_nonneg_left hx h0.le
    linarith
  have hy : s * (1 - s) * (|t| * |R| * r) ≤ s * (1 - s) * (ρ / 2 * r ^ 2) +
      s * (1 - s) * (t ^ 2 * R ^ 2 / (2 * ρ)) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (young hρ) (mul_pos h0 hs).le
  rw [Real.mul_rpow (hc.nonneg x) (Real.exp_pos _).le, ← Real.exp_mul]
  calc
    _ = a x ^ s * a y ^ (1 - s) * Real.exp (t * h x * s) := by ring
    _ ≤ a z * Real.exp (-(ρ / 2 * (s * (1 - s) * ∑ i, (x i - y i) ^ 2))) *
        Real.exp (t * h x * s) :=
      mul_le_mul_of_nonneg_right (hc.rpow_le x y h0 h1) (Real.exp_pos _).le
    _ = a z * Real.exp (-(ρ / 2 * (s * (1 - s) * r ^ 2)) + t * h x * s) := by
      rw [hr, Real.exp_add, mul_assoc]
    _ ≤ a z * Real.exp (s * (1 - s) * (t ^ 2 * R ^ 2 / (2 * ρ)) + s * t * h z) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hc.nonneg z)
      linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- The Prékopa–Leindler inequality for real integrals over `ℝ^ι`. -/
theorem prekopaLeindler_real {f g k : (ι → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hk0 : ∀ x, 0 ≤ k x) (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (hfi : Integrable f) (hgi : Integrable g) (hki : Integrable k) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (hfg : ∀ x y, f x ^ s * g y ^ (1 - s) ≤ k (s • x + (1 - s) • y)) :
    (∫ x, f x) ^ s * (∫ x, g x) ^ (1 - s) ≤ ∫ x, k x := by
  have hs := (sub_pos.mpr h1).le
  have hp := OAI.AsymptoticStatistics.prekopaLeindler hf.ennreal_ofReal hg.ennreal_ofReal
    hk.ennreal_ofReal h0 h1 fun x y ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) h0.le, ENNReal.ofReal_rpow_of_nonneg (hg0 y) hs,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 x) s)]
      exact ENNReal.ofReal_le_ofReal (hfg x y)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
    ← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hf0) h0.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hg0) hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hf0) s)] at hp
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hk0)).mp hp

private theorem integrable_tilt (hai : Integrable a) (hm : Measurable h)
    (hb : ∀ x, |h x| ≤ M) (t : ℝ) : Integrable fun x ↦ a x * Real.exp (t * h x) := by
  refine hai.mul_bdd (c := Real.exp (|t| * M)) (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)

/-- The logarithmic moment bound for a probability density of curvature `ρ`. -/
theorem HasCurvature.integral_exp_le (hc : HasCurvature a ρ) (hρ : 0 < ρ) (ham : Measurable a)
    (hai : Integrable a) (ha1 : ∫ x, a x = 1) (hm : Measurable h) (hb : ∀ x, |h x| ≤ M)
    (hl : ∀ x y, |h x - h y| ≤ R * √(∑ i, (x i - y i) ^ 2)) (t : ℝ) :
    ∫ x, a x * Real.exp (t * h x) ≤
      Real.exp (t * ∫ x, a x * h x) * Real.exp (t ^ 2 * R ^ 2 / (2 * ρ)) := by
  set c := t ^ 2 * R ^ 2 / (2 * ρ)
  set m := ∫ x, a x * h x
  set Z := ∫ x, a x * Real.exp (t * h x)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hZ : 0 < Z := by
    have hle : ∀ x, Real.exp (-(|t| * M)) * a x ≤ a x * Real.exp (t * h x) := fun x ↦ by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hc.nonneg x)
      have := (neg_abs_le (t * h x))
      rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)
      linarith
    have := integral_mono (hai.const_mul _) (integrable_tilt hai hm hb t) hle
    rw [integral_const_mul, ha1, mul_one] at this
    exact (Real.exp_pos _).trans_le this
  have key : ∀ s : ℝ, 0 < s → s < 1 → s * (|t| * M) ≤ 1 →
      Real.log Z ≤ (1 - s) * c + t * m + s * (|t| * M) ^ 2 := by
    intro s h0 h1 hsm
    have hi := integrable_tilt hai hm hb (s * t)
    have hp := prekopaLeindler_real (f := fun x ↦ a x * Real.exp (t * h x)) (g := a)
      (k := fun x ↦ Real.exp (s * (1 - s) * c) * (a x * Real.exp (s * t * h x)))
      (fun x ↦ mul_nonneg (hc.nonneg x) (Real.exp_pos _).le) hc.nonneg
      (fun x ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (hc.nonneg x) (Real.exp_pos _).le))
      (by fun_prop) ham (by fun_prop) (integrable_tilt hai hm hb t) hai (hi.const_mul _) h0 h1
      (pointwise hc hρ hl t h0 h1)
    rw [ha1, Real.one_rpow, mul_one, integral_const_mul] at hp
    have hah : Integrable fun x ↦ a x * h x :=
      hai.mul_bdd (c := M) hm.aestronglyMeasurable (.of_forall hb)
    have hW : ∫ x, a x * Real.exp (s * t * h x) ≤ 1 + s * t * m + (s * (|t| * M)) ^ 2 := by
      have hle : ∀ x, a x * Real.exp (s * t * h x) ≤
          a x + s * t * (a x * h x) + (s * (|t| * M)) ^ 2 * a x := fun x ↦ by
        have habs : |s * t * h x| ≤ s * (|t| * M) := by
          rw [abs_mul, abs_mul, abs_of_pos h0, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)) h0.le
        have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (habs.trans hsm))).2
        have h3 : (s * t * h x) ^ 2 ≤ (s * (|t| * M)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have := mul_le_mul_of_nonneg_left (show Real.exp (s * t * h x) ≤
          1 + s * t * h x + (s * (|t| * M)) ^ 2 by linarith) (hc.nonneg x)
        linarith
      have := integral_mono hi ((hai.add (hah.const_mul (s * t))).add (hai.const_mul _)) hle
      refine this.trans_eq ?_
      rw [integral_add' (hai.add (hah.const_mul (s * t))) (hai.const_mul _),
        integral_add' hai (hah.const_mul (s * t)), integral_const_mul, integral_const_mul, ha1,
        mul_one]
    have hWpos : 0 < ∫ x, a x * Real.exp (s * t * h x) :=
      pos_of_mul_pos_right ((Real.rpow_pos_of_pos hZ s).trans_le hp) (Real.exp_pos _).le
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZ s) hp
    rw [Real.log_rpow hZ, Real.log_mul (Real.exp_pos _).ne' hWpos.ne', Real.log_exp] at hlog
    have hW' := (Real.log_le_sub_one_of_pos hWpos).trans (sub_le_sub_right hW 1)
    have hfin : s * Real.log Z ≤ s * ((1 - s) * c + t * m + s * (|t| * M) ^ 2) := by
      calc
        _ ≤ s * (1 - s) * c + (1 + s * t * m + (s * (|t| * M)) ^ 2 - 1) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left hfin h0
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) * c + t * m + s * (|t| * M) ^ 2) (𝓝[>] 0)
      (𝓝 (t * m + c)) := by
    have : Continuous fun s : ℝ ↦ (1 - s) * c + t * m + s * (|t| * M) ^ 2 := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert h using 2
    ring
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Real.log Z ≤ (1 - s) * c + t * m + s * (|t| * M) ^ 2 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (|t| * M) < 1 := by
      have hcont : Continuous fun s : ℝ ↦ s * (|t| * M) := by fun_prop
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const (by simp))
    filter_upwards [self_mem_nhdsWithin, h1, h2] with s h0 h1 h2
    exact key s h0 h1 h2.le
  have := ge_of_tendsto hlim hev
  rw [← Real.exp_add]
  exact (Real.log_le_iff_le_exp hZ).mp this

/-- **Concentration under curvature.** Let `a` be a probability density on `ℝ^n` whose curvature is
`ρ > 0`. A bounded function that is `R`-Lipschitz in the Euclidean distance is sub-Gaussian around
its mean, with variance proxy `R² / ρ`. The bound does not depend on the dimension. -/
theorem HasCurvature.hasSubgaussianMGF (hc : HasCurvature a ρ) (hρ : 0 < ρ) (ham : Measurable a)
    (hai : Integrable a) (ha1 : ∫ x, a x = 1) (hm : Measurable h) (hb : ∀ x, |h x| ≤ M)
    (hl : ∀ x y, |h x - h y| ≤ R * √(∑ i, (x i - y i) ^ 2)) :
    HasSubgaussianMGF (fun x ↦ h x - ∫ y, a y * h y) (R ^ 2 / ρ).toNNReal
      (volume.withDensity fun x ↦ ENNReal.ofReal (a x)) := by
  have hint (g : (ι → ℝ) → ℝ) :
      ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (a x)) = ∫ x, a x * g x := by
    rw [integral_withDensity_eq_integral_toReal_smul ham.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [ENNReal.toReal_ofReal (hc.nonneg x), smul_eq_mul])
  have hb' : ∀ x, |h x - ∫ y, a y * h y| ≤ M + |∫ y, a y * h y| := fun x ↦
    (abs_sub _ _).trans (by simpa using hb x)
  constructor
  · intro t
    rw [integrable_withDensity_iff ham.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_tilt hai (hm.sub_const _) hb' t).congr (.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hc.nonneg x), mul_comm]
  · intro t
    rw [mgf, hint]
    have h1 := hc.integral_exp_le hρ ham hai ha1 hm hb hl t
    have h2 : ∫ x, a x * Real.exp (t * (h x - ∫ y, a y * h y)) =
        Real.exp (-(t * ∫ y, a y * h y)) * ∫ x, a x * Real.exp (t * h x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only
      rw [show t * (h x - ∫ y, a y * h y) = -(t * ∫ y, a y * h y) + t * h x by ring, Real.exp_add]
      ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      Real.coe_toNNReal _ (by positivity)]
    congr 1
    field_simp

end StatMech.LogConcave
