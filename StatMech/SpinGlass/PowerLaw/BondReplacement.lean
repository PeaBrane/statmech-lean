module

public import StatMech.SpinGlass.ReplicaVariance
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

/-!
# Replacing one bond in a two-replica test

The Lindeberg step in the selected-bond argument of ChatGPT and Chan Tin Ping,
*Low-temperature order in one-dimensional spin glasses with power-law interactions*,
QRS revision df3c65a, §8.1. We differentiate the normalized exponential tilt of the
product weight. Its score is the sum of the two spin products. The bounds are uniform
over finite priors, including those with vanishing masses.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace StatMech.SpinGlass.PowerLaw

variable {S : Type*} [Fintype S] (w : Weight S) (s : S → ℝ)

/-- Insert one bond with coefficient `x` and spin product `s` into a prior weight. -/
def bondTilt (x : ℝ) : Weight S where
  mass i := w.mass i * Real.exp (x * s i)
  nonneg i := mul_nonneg (w.nonneg i) (Real.exp_pos _).le
  pos := by
    have h : ∃ i, 0 < w.mass i := by
      by_contra! hn
      exact w.pos.not_ge (sum_nonpos fun i _ ↦ hn i)
    obtain ⟨i, hi⟩ := h
    exact sum_pos' (fun j _ ↦ mul_nonneg (w.nonneg j) (Real.exp_pos _).le)
      ⟨i, mem_univ _, mul_pos hi (Real.exp_pos _)⟩

/-- Both replicas see the same bond coefficient and are conditionally independent. -/
def bondPair (F : S → S → ℝ) (x : ℝ) : ℝ :=
  ReplicaVariance.pairMean (bondTilt w s x) F

namespace BondReplacement

private def weighted (f : S → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w.mass i * Real.exp (x * s i) * f i

private theorem weighted_one (x : ℝ) :
    weighted w s 1 x = (bondTilt w s x).total := by
  simp only [weighted, Pi.one_apply, mul_one, Weight.total, bondTilt]

private theorem denom_ne (x : ℝ) : weighted w s 1 x ≠ 0 := by
  rw [weighted_one]
  exact (bondTilt w s x).total_pos.ne'

private def mean (f : S → ℝ) : ℝ → ℝ := weighted w s f / weighted w s 1

private theorem mean_eq (f : S → ℝ) (x : ℝ) :
    mean w s f x = (bondTilt w s x).expect f := by
  rw [mean, Pi.div_apply, weighted_one, div_eq_inv_mul]
  simp only [Weight.expect, smul_eq_mul, weighted, bondTilt]

private theorem smooth (f : S → ℝ) : ContDiff ℝ 3 (mean w s f) := by
  have h (g : S → ℝ) : ContDiff ℝ 3 (weighted w s g) := by
    unfold weighted
    fun_prop
  exact (h f).div (h 1) (denom_ne w s)

private theorem weighted_deriv (f : S → ℝ) (x : ℝ) :
    HasDerivAt (weighted w s f) (weighted w s (s * f) x) x := by
  unfold weighted
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [Pi.mul_apply, mul_assoc] using
    (((hasDerivAt_mul_const (x := x) (s i)).exp).const_mul (w.mass i)).mul_const (f i)

private def d₁ (f : S → ℝ) (x : ℝ) : ℝ :=
  mean w s (s * f) x - mean w s f x * mean w s s x

private def d₂ (f : S → ℝ) (x : ℝ) : ℝ :=
  d₁ w s (s * f) x - (d₁ w s f x * mean w s s x + mean w s f x * d₁ w s s x)

private def d₃ (f : S → ℝ) (x : ℝ) : ℝ :=
  d₂ w s (s * f) x - ((d₂ w s f x * mean w s s x + d₁ w s f x * d₁ w s s x) +
    (d₁ w s f x * d₁ w s s x + mean w s f x * d₂ w s s x))

private theorem deriv_mean (f : S → ℝ) (x : ℝ) :
    HasDerivAt (mean w s f) (d₁ w s f x) x := by
  have hn := denom_ne w s x
  convert (weighted_deriv w s f x).div (weighted_deriv w s 1 x) hn using 1
  · rfl
  simp only [d₁, mean, Pi.div_apply, mul_one]
  field_simp

private theorem deriv_d₁ (f : S → ℝ) (x : ℝ) :
    HasDerivAt (d₁ w s f) (d₂ w s f x) x :=
  (deriv_mean w s (s * f) x).sub ((deriv_mean w s f x).mul (deriv_mean w s s x))

private theorem deriv_d₂ (f : S → ℝ) (x : ℝ) :
    HasDerivAt (d₂ w s f) (d₃ w s f x) x :=
  (deriv_d₁ w s (s * f) x).sub (((deriv_d₁ w s f x).mul (deriv_mean w s s x)).add
    ((deriv_mean w s f x).mul (deriv_d₁ w s s x)))

private theorem abs_mean {f : S → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) (x : ℝ) :
    |mean w s f x| ≤ M := by
  rw [mean_eq, abs_le]
  constructor
  · simpa only [Weight.expect_const] using
      (bondTilt w s x).expect_mono (f := fun _ ↦ -M) (g := f) (fun i ↦ (abs_le.mp (hf i)).1)
  simpa only [Weight.expect_const] using
    (bondTilt w s x).expect_mono (f := f) (g := fun _ ↦ M) (fun i ↦ (abs_le.mp (hf i)).2)

private theorem mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

private theorem sub_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

variable {s} (hs : ∀ i, |s i| ≤ 2) {f : S → ℝ} {M : ℝ}

include hs

private theorem abs_d₁ (hf : ∀ i, |f i| ≤ M) (x : ℝ) :
    |d₁ w s f x| ≤ 4 * M := by
  refine (sub_bound (abs_mean w s (f := s * f) (fun i ↦ mul_bound (hs i) (hf i)) x)
    (mul_bound (abs_mean w s hf x) (abs_mean w s hs x))).trans ?_
  linarith

-- Both terms in the variance belong to [0,4].
private theorem score_variance (x : ℝ) : |d₁ w s s x| ≤ 4 := by
  have h := abs_mean w s (f := s * s) (fun i ↦ mul_bound (hs i) (hs i)) x
  have k := mul_bound (abs_mean w s hs x) (abs_mean w s hs x)
  have h0 : 0 ≤ mean w s (s * s) x := by
    rw [mean_eq]
    simpa only [Weight.expect_const] using (bondTilt w s x).expect_mono
      (f := fun _ ↦ (0 : ℝ)) (g := s * s) (fun i ↦ mul_self_nonneg (s i))
  unfold d₁
  rw [abs_le]
  constructor <;> linarith [le_abs_self (mean w s (s * s) x),
    le_abs_self (mean w s s x * mean w s s x), mul_self_nonneg (mean w s s x)]

private theorem abs_d₂ (hf : ∀ i, |f i| ≤ M) (x : ℝ) :
    |d₂ w s f x| ≤ 20 * M := by
  refine (sub_bound (abs_d₁ w hs (f := s * f) (fun i ↦ mul_bound (hs i) (hf i)) x)
    (add_bound (mul_bound (abs_d₁ w hs hf x) (abs_mean w s hs x))
      (mul_bound (abs_mean w s hf x) (score_variance w hs x)))).trans ?_
  linarith

private theorem abs_d₃ (hf : ∀ i, |f i| ≤ 1) (x : ℝ) :
    |d₃ w s f x| ≤ 192 := by
  have h := mul_bound (abs_d₁ w hs hf x) (score_variance w hs x)
  refine (sub_bound (abs_d₂ w hs (f := s * f) (fun i ↦ mul_bound (hs i) (hf i)) x)
    (add_bound (add_bound (mul_bound (abs_d₂ w hs hf x) (abs_mean w s hs x)) h)
      (add_bound h (mul_bound (abs_mean w s hf x) (abs_d₂ w hs hs x))))).trans ?_
  norm_num

private theorem third_bound (hf : ∀ i, |f i| ≤ 1) (x : ℝ) :
    |iteratedDeriv 3 (mean w s f) x| ≤ 192 := by
  have h₁ : deriv (mean w s f) = d₁ w s f := funext fun y ↦ (deriv_mean w s f y).deriv
  have h₂ : deriv (d₁ w s f) = d₂ w s f := funext fun y ↦ (deriv_d₁ w s f y).deriv
  have h₃ : deriv (d₂ w s f) = d₃ w s f := funext fun y ↦ (deriv_d₂ w s f y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂, h₃]
  exact abs_d₃ w hs hf x

omit hs

private def pairPrior : Weight (S × S) where
  mass p := w.mass p.1 * w.mass p.2
  nonneg p := mul_nonneg (w.nonneg _) (w.nonneg _)
  pos := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul]
    exact mul_pos w.pos w.pos

private theorem pair_expect (F : S → S → ℝ) :
    (pairPrior w).expect (Function.uncurry F) = ReplicaVariance.pairMean w F := by
  have ht : (pairPrior w).total = w.total * w.total := by
    simp only [Weight.total, pairPrior, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  simp only [ReplicaVariance.pairMean, Weight.expect_prob, Weight.prob, ht, mul_inv]
  simp only [pairPrior, Fintype.sum_prod_type, mul_sum, Function.uncurry]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

private def pairScore (s : S → ℝ) (p : S × S) : ℝ := s p.1 + s p.2

private theorem pair_eq (s : S → ℝ) (F : S → S → ℝ) :
    bondPair w s F = mean (pairPrior w) (pairScore s) (Function.uncurry F) := by
  funext x
  have h : bondTilt (pairPrior w) (pairScore s) x = pairPrior (bondTilt w s x) := by
    unfold bondTilt pairPrior
    congr 1
    funext p
    simp only [pairScore, mul_add, Real.exp_add]
    ring
  rw [mean_eq, h, pair_expect, bondPair]

private theorem cubic {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (h : ∀ t, |iteratedDeriv 3 g t| ≤ 192) (x : ℝ) :
    |g x - (g 0 + deriv g 0 * x + iteratedDeriv 2 g 0 / 2 * x ^ 2)| ≤ 32 * |x| ^ 3 := by
  by_cases hx : 0 = x
  · simp [← hx]
  obtain ⟨y, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hg.contDiffOn
  have hi (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k g (Set.uIcc 0 x) 0 = iteratedDeriv k g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (hg.contDiffAt.of_le (by exact_mod_cast hk)) Set.left_mem_uIcc
  have hp : taylorWithinEval g 2 (Set.uIcc 0 x) 0 x =
      g 0 + deriv g 0 * x + iteratedDeriv 2 g 0 / 2 * x ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hi 1 (by decide),
      hi 2 (by decide), iteratedDeriv_one]
    norm_num [smul_eq_mul]
    ring
  rw [← hp, he, sub_zero, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  linarith only [mul_le_mul_of_nonneg_right (h y) (pow_nonneg (abs_nonneg x) 3)]

end BondReplacement

open BondReplacement

variable {s} {F : S → S → ℝ}

/-- The third derivative is uniformly bounded for the two-replica test. -/
theorem bondPair_third_bound (hs : ∀ i, |s i| ≤ 1) (hF : ∀ i j, |F i j| ≤ 1) (x : ℝ) :
    |iteratedDeriv 3 (bondPair w s F) x| ≤ 192 := by
  rw [pair_eq]
  apply third_bound (pairPrior w)
  · intro p
    exact (add_bound (hs p.1) (hs p.2)).trans (by norm_num)
  exact fun p ↦ hF p.1 p.2

/-- Expand at the deleted bond. The coefficients are independent of the replacement law. -/
theorem bondPair_taylor (hs : ∀ i, |s i| ≤ 1) (hF : ∀ i j, |F i j| ≤ 1) (x : ℝ) :
    |bondPair w s F x - (bondPair w s F 0 + deriv (bondPair w s F) 0 * x +
      iteratedDeriv 2 (bondPair w s F) 0 / 2 * x ^ 2)| ≤ 32 * |x| ^ 3 := by
  refine cubic ?_ (bondPair_third_bound w hs hF) x
  rw [pair_eq]
  exact smooth _ _ _

namespace BondReplacement

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem lower_moment (hμ : Integrable (fun x ↦ |x| ^ 3) μ)
    (n : ℕ) (hn : n ≤ 3) : Integrable (fun x ↦ x ^ n) μ := by
  refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  change |x| ^ n ≤ 1 + |x| ^ 3
  rcases le_total |x| 1 with hx | hx
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ hx hn).trans (le_add_of_nonneg_left zero_le_one)

private theorem integral_cubic {g : ℝ → ℝ} {a b c K : ℝ} (hg : Continuous g)
    (h : ∀ x, |g x - (a + b * x + c * x ^ 2)| ≤ K * |x| ^ 3)
    (hμ : Integrable (fun x ↦ |x| ^ 3) μ) :
    |(∫ x, g x ∂μ) - (a + b * (∫ x, x ∂μ) + c * (∫ x, x ^ 2 ∂μ))| ≤
      K * (∫ x, |x| ^ 3 ∂μ) := by
  have h₁ : Integrable (fun x ↦ x) μ := by simpa using lower_moment hμ 1 (by decide)
  have hb := h₁.const_mul b
  have hc := (lower_moment hμ 2 (by decide)).const_mul c
  have hab : Integrable (fun x ↦ a + b * x) μ := (integrable_const _).add hb
  have hp : Integrable (fun x ↦ a + b * x + c * x ^ 2) μ := hab.add hc
  have he : ∀ᵐ x ∂μ, ‖g x - (a + b * x + c * x ^ 2)‖ ≤ K * |x| ^ 3 :=
    .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using h x
  have hr : Integrable (fun x ↦ g x - (a + b * x + c * x ^ 2)) μ :=
    (hμ.const_mul K).mono' (by fun_prop) he
  have hi : Integrable g μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hr.add hp
  have ht := norm_integral_le_of_norm_le (hμ.const_mul K) he
  rw [Real.norm_eq_abs, integral_sub hi hp, integral_add hab hc,
    integral_add (integrable_const a) hb, integral_const_mul, integral_const_mul,
    integral_const_mul] at ht
  simpa using ht

/-- Real probability laws matching their first two moments cancel a common quadratic.
Only the third absolute moments of the two laws being compared enter the error. -/
theorem replacement_of_cubic {g : ℝ → ℝ} {a b c K : ℝ} (hg : Continuous g)
    (h : ∀ x, |g x - (a + b * x + c * x ^ 2)| ≤ K * |x| ^ 3)
    (hμ : Integrable (fun x ↦ |x| ^ 3) μ) (hν : Integrable (fun x ↦ |x| ^ 3) ν)
    (h₁ : (∫ x, x ∂μ) = ∫ x, x ∂ν) (h₂ : (∫ x, x ^ 2 ∂μ) = ∫ x, x ^ 2 ∂ν) :
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ K * ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂ν) := by
  have h₃ := integral_cubic hg h hμ
  have h₄ := integral_cubic hg h hν
  rw [h₁, h₂] at h₃
  rw [abs_sub_comm] at h₄
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h₃ h₄)

end BondReplacement

/-- Replace one multiplier in a two-replica average. The deterministic scale may
include the inverse temperature and the spatial decay of the bond. -/
theorem bondPair_replacement (hs : ∀ i, |s i| ≤ 1) (hF : ∀ i j, |F i j| ≤ 1)
    (t : ℝ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x ↦ |x| ^ 3) μ) (hν : Integrable (fun x ↦ |x| ^ 3) ν)
    (h₁ : (∫ x, x ∂μ) = ∫ x, x ∂ν) (h₂ : (∫ x, x ^ 2 ∂μ) = ∫ x, x ^ 2 ∂ν) :
    |(∫ x, bondPair w s F (t * x) ∂μ) - ∫ x, bondPair w s F (t * x) ∂ν| ≤
      32 * |t| ^ 3 * ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂ν) := by
  refine replacement_of_cubic (a := bondPair w s F 0) (b := deriv (bondPair w s F) 0 * t)
    (c := iteratedDeriv 2 (bondPair w s F) 0 / 2 * t ^ 2) ?_ ?_ hμ hν h₁ h₂
  · rw [pair_eq]
    exact (smooth _ _ _).continuous.comp (continuous_const.mul continuous_id)
  intro x
  simpa only [abs_mul, mul_pow, mul_assoc] using bondPair_taylor w hs hF (t * x)

end StatMech.SpinGlass.PowerLaw
