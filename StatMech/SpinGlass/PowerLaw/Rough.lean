module

public import StatMech.Finite.Probability
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounded scores for general bond laws

The terminal step of the block argument adapted from ChatGPT and Chan (QRS df3c65a, §8).
We use the sign of a comparison with an independent copy as a bounded score. The
two conditional spin weights may be unequal or one may vanish. The disorder may
have atoms, and no symmetry or Gaussian perturbation is required.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.SpinGlass.PowerLaw

/-- Weights for spin product +1 and −1 with the selected bond removed. -/
structure BondPrior where
  plus : ℝ
  minus : ℝ
  plus_nonneg : 0 ≤ plus
  minus_nonneg : 0 ≤ minus
  total_pos : 0 < plus + minus

namespace BondPrior

variable (w : BondPrior)

/-- Conditional spin product at exponent coefficient `t`. Both weights have been
multiplied by `exp t` to cancel the negative exponent. -/
def mean (t : ℝ) : ℝ :=
  (w.plus * Real.exp (2 * t) - w.minus) / (w.plus * Real.exp (2 * t) + w.minus)

private theorem denom_pos (t : ℝ) : 0 < w.plus * Real.exp (2 * t) + w.minus := by
  rcases w.plus_nonneg.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add]
    simpa [← h] using w.total_pos
  exact add_pos_of_pos_of_nonneg (mul_pos h (Real.exp_pos _)) w.minus_nonneg

theorem mean_mem (t : ℝ) : -1 ≤ w.mean t ∧ w.mean t ≤ 1 := by
  unfold mean
  rw [le_div_iff₀ (w.denom_pos t), div_le_iff₀ (w.denom_pos t)]
  constructor
  · linarith [mul_nonneg w.plus_nonneg (Real.exp_pos (2 * t)).le]
  · linarith [w.minus_nonneg]

private theorem odds (t s : ℝ) :
    (1 + w.mean t) * (1 - w.mean s) =
      Real.exp (2 * (t - s)) * ((1 - w.mean t) * (1 + w.mean s)) := by
  have ht := w.denom_pos t
  have hs := w.denom_pos s
  unfold mean
  field_simp
  rw [show 2 * t = 2 * (t - s) + 2 * s by ring, Real.exp_add]
  ring

private theorem response {t s u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hd : u ≤ 2 * (t - s)) :
    u * (1 - w.mean t ^ 2) ≤ 4 * (w.mean t - w.mean s) ∧
    u * (1 - w.mean s ^ 2) ≤ 4 * (w.mean t - w.mean s) := by
  obtain ⟨ht, ht'⟩ := w.mean_mem t
  obtain ⟨hs, hs'⟩ := w.mean_mem s
  have hprod := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1 + w.mean s by linarith)
  have hbase : u * ((1 - w.mean t) * (1 + w.mean s)) ≤ 2 * (w.mean t - w.mean s) := by
    have he : u + 1 ≤ Real.exp (2 * (t - s)) := by
      linarith only [hd, Real.add_one_le_exp (2 * (t - s))]
    have hle := mul_le_mul_of_nonneg_right he hprod
    linarith only [hle, w.odds t s]
  have hm : 0 ≤ w.mean t - w.mean s := by linarith only [hbase, mul_nonneg hu hprod]
  have hupper : u * ((1 + w.mean t) * (1 - w.mean s)) ≤ 4 * (w.mean t - w.mean s) := by
    linarith only [hbase, mul_le_mul_of_nonneg_right hu' hm]
  constructor
  · apply le_trans _ hupper
    apply mul_le_mul_of_nonneg_left _ hu
    linarith only [mul_nonneg (show 0 ≤ 1 + w.mean t by linarith) hm]
  · apply le_trans _ hupper
    apply mul_le_mul_of_nonneg_left _ hu
    linarith only [mul_nonneg (sub_nonneg.mpr hs') hm]

/-- One comparison controls the conditional variance at the first endpoint.
The gain can be any number up to one bounded by twice the exponent gap. -/
theorem signed_response {θ x y u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hd : u ≤ 2 * (θ * |x - y|)) :
    u * (1 - w.mean (θ * x) ^ 2) ≤
      4 * (Real.sign (x - y) * (w.mean (θ * x) - w.mean (θ * y))) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [Real.sign_of_neg (sub_neg.mpr h), neg_one_mul, neg_sub]
    rw [abs_of_neg (sub_neg.mpr h), neg_sub, mul_sub] at hd
    exact (w.response hu hu' hd).2
  · simp only [sub_self, abs_zero, mul_zero] at hd
    simp [le_antisymm hd hu]
  rw [Real.sign_of_pos (sub_pos.mpr h), one_mul]
  rw [abs_of_pos (sub_pos.mpr h), mul_sub] at hd
  exact (w.response hu hu' hd).1

end BondPrior

variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (X : Ω → ℝ)

/-- Compare a bond with an independent copy, scoring a tie as zero. -/
def rankScore (x : ℝ) : ℝ := μ.expect fun j ↦ Real.sign (x - X j)

theorem rankScore_abs_le (x : ℝ) : |rankScore μ X x| ≤ 1 := by
  rw [abs_le]
  constructor
  · refine (μ.expect_const (-1 : ℝ)).symm.le.trans (μ.expect_mono fun j ↦ ?_)
    rcases Real.sign_apply_eq (x - X j) with h | h | h <;> rw [h] <;> norm_num
  · refine (μ.expect_mono ?_).trans (μ.expect_const (1 : ℝ)).le
    intro j
    rcases Real.sign_apply_eq (x - X j) with h | h | h <;> rw [h] <;> norm_num

private theorem copy_exchange (f : Ω → Ω → ℝ) :
    (μ.expect fun i ↦ μ.expect fun j ↦ f i j) = μ.expect fun j ↦ μ.expect fun i ↦ f i j := by
  simp only [Weight.expect_prob, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

private theorem left_mul (a : ℝ) (f : Ω → ℝ) :
    (μ.expect fun i ↦ a * f i) = a * μ.expect f := μ.expect_smul a f

/-- Symmetrization with the two copies of the same law, including the diagonal. -/
theorem rankScore_exchange (m : Ω → ℝ) :
    (μ.expect fun i ↦ μ.expect fun j ↦ Real.sign (X i - X j) * (m i - m j)) =
      2 * μ.expect (fun i ↦ rankScore μ X (X i) * m i) := by
  have hpair (i j : Ω) :
      Real.sign (X i - X j) * (m i - m j) =
        Real.sign (X i - X j) * m i + Real.sign (X j - X i) * m j := by
    rw [show X j - X i = -(X i - X j) by ring, Real.sign_neg]
    ring
  have h := copy_exchange μ (fun i j ↦ Real.sign (X j - X i) * m j)
  simp only [hpair, Weight.expect_add]
  rw [h, two_mul]
  simp only [rankScore, Weight.expect_prob, sum_mul, mul_assoc]

theorem rankScore_centered : (μ.expect fun i ↦ rankScore μ X (X i)) = 0 := by
  have h := rankScore_exchange μ X (fun _ ↦ 1)
  simp only [sub_self, mul_zero, Weight.expect_const, mul_one] at h
  linarith

/-- Probability that a fresh sample is at distance at least `δ` from `x`. -/
def separationMass (δ x : ℝ) : ℝ :=
  μ.expect fun j ↦ if δ ≤ |x - X j| then (1 : ℝ) else 0

/-- The response constant is independent of both the prior and the bond strength. -/
def responseConstant (p δ : ℝ) : ℝ := p * min 1 δ / 8

theorem responseConstant_pos {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    0 < responseConstant p δ := by
  unfold responseConstant
  positivity

/-- Terminal response to a bond drawn from an arbitrary finite law. Only the probability
of a separated fresh sample is used, uniformly in the observed value. -/
theorem terminalResponse (w : BondPrior) {p δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ)
    (hsep : ∀ x, p ≤ separationMass μ X δ x) :
    responseConstant p δ * min 1 θ * μ.expect (fun i ↦ 1 - w.mean (θ * X i) ^ 2) ≤
      μ.expect (fun i ↦ rankScore μ X (X i) * w.mean (θ * X i)) := by
  let m := fun i ↦ w.mean (θ * X i)
  let a := min 1 θ * min 1 δ
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) zero_le_one).trans
      (by simp)
  have hrow (i : Ω) : p * a * (1 - m i ^ 2) ≤
      4 * μ.expect (fun j ↦ Real.sign (X i - X j) * (m i - m j)) := by
    have hv : 0 ≤ 1 - m i ^ 2 := by
      obtain ⟨hl, hr⟩ := w.mean_mem (θ * X i)
      unfold m
      nlinarith
    calc
      _ ≤ (a * (1 - m i ^ 2)) * separationMass μ X δ (X i) := by
        rw [mul_comm _ (separationMass _ _ _ _), mul_assoc p a]
        exact mul_le_mul_of_nonneg_right (hsep _) (mul_nonneg ha hv)
      _ ≤ _ := by
        unfold separationMass
        rw [← left_mul, ← left_mul]
        refine μ.expect_mono fun j ↦ ?_
        split
        next hj =>
          rw [mul_one]
          have hd : a ≤ θ * |X i - X j| :=
            mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans hj) (by positivity) hθ
          exact w.signed_response ha ha' (by linarith only [hd, ha])
        next =>
          rw [mul_zero]
          simpa only [zero_mul] using w.signed_response (θ := θ) (x := X i) (y := X j)
            (u := 0) le_rfl zero_le_one (by positivity)
  have hint := μ.expect_mono hrow
  rw [left_mul, left_mul, rankScore_exchange] at hint
  unfold responseConstant
  unfold a m at hint
  linarith only [hint]

private theorem diff_sq_mean :
    (μ.expect fun i ↦ μ.expect fun j ↦ (X i - X j) ^ 2) =
      2 * (μ.expect (fun i ↦ X i ^ 2) - μ.expect X ^ 2) := by
  have h (i j : Ω) :
      (X i - X j) ^ 2 = X i ^ 2 + (-2 * X i) * X j + X j ^ 2 := by ring
  simp only [h, Weight.expect_add, Weight.expect_const, left_mul]
  have h' (i : Ω) : -2 * X i * μ.expect X = (-2 * μ.expect X) * X i := by ring
  simp only [h', left_mul]
  ring

/-- Two samples both within `s/2` of a fixed point are within `s` of each other.
The bounded component alone gives a lower bound uniform in the point. -/
theorem separationMass_of_variance {M s : ℝ} (hM : 0 < M)
    (hb : ∀ i, |X i| ≤ M)
    (hv : s ^ 2 ≤ μ.expect (fun i ↦ X i ^ 2) - μ.expect X ^ 2) (x : ℝ) :
    s ^ 2 / (8 * M ^ 2) ≤ separationMass μ X (s / 2) x := by
  let far := fun i ↦ if s / 2 ≤ |x - X i| then (1 : ℝ) else 0
  have hfar (i : Ω) : 0 ≤ far i := by unfold far; split <;> norm_num
  have hpair (i j : Ω) :
      (X i - X j) ^ 2 ≤ s ^ 2 + 4 * M ^ 2 * (far i + far j) := by
    have hbd : (X i - X j) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs (X i - X j)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hb i, hb j])) _
    by_cases hi : s / 2 ≤ |x - X i|
    · rw [show far i = 1 from ite_eq_left hi]
      linarith only [hbd, sq_nonneg s, mul_nonneg (sq_nonneg M) (hfar j)]
    by_cases hj : s / 2 ≤ |x - X j|
    · rw [show far j = 1 from ite_eq_left hj]
      linarith only [hbd, sq_nonneg s, mul_nonneg (sq_nonneg M) (hfar i)]
    rw [show far i = 0 from ite_eq_right hi, show far j = 0 from ite_eq_right hj, add_zero,
      mul_zero, add_zero, ← sq_abs (X i - X j)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h := abs_sub_le (X i) x (X j)
    rw [abs_sub_comm (X i) x] at h
    linarith
  have hsum := μ.expect_mono fun i ↦ μ.expect_mono (hpair i)
  rw [diff_sq_mean] at hsum
  simp only [Weight.expect_add, Weight.expect_const, left_mul] at hsum
  rw [div_le_iff₀ (by positivity)]
  change s ^ 2 ≤ μ.expect far * (8 * M ^ 2)
  linarith only [hv, hsum]

/-- The full distribution need only dominate a bounded component. Its other values
enter neither the response coefficient nor the hypotheses on moments. -/
theorem terminalResponse_of_component {Γ : Type*} [Fintype Γ] (ν : Weight Γ) (Y : Γ → ℝ)
    (w : BondPrior) {p M s θ : ℝ} (hp : 0 < p) (hM : 0 < M) (hs : 0 < s) (hθ : 0 ≤ θ)
    (hdom : ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) →
      p * ν.expect (fun j ↦ f (Y j)) ≤ μ.expect (fun i ↦ f (X i)))
    (hb : ∀ j, |Y j| ≤ M)
    (hv : s ^ 2 ≤ ν.expect (fun j ↦ Y j ^ 2) - ν.expect Y ^ 2) :
    responseConstant (p * (s ^ 2 / (8 * M ^ 2))) (s / 2) * min 1 θ *
      μ.expect (fun i ↦ 1 - w.mean (θ * X i) ^ 2) ≤
      μ.expect (fun i ↦ rankScore μ X (X i) * w.mean (θ * X i)) := by
  apply terminalResponse μ X w (by positivity) hθ
  intro x
  refine (mul_le_mul_of_nonneg_left
    (separationMass_of_variance ν Y hM hb hv x) hp.le).trans ?_
  exact hdom (fun y ↦ if s / 2 ≤ |x - y| then 1 else 0) (by intro y; split <;> norm_num)

open Filter
open scoped Topology

section GeneralLaw
open MeasureTheory

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- Rank score for a Borel probability law, with no integrability assumption on the bond. -/
def bondScore (x : ℝ) : ℝ := ∫ y, Real.sign (x - y) ∂P

private theorem sign_measurable : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem bondScore_measurable : Measurable (bondScore P) := by
  have h : Measurable (fun z : ℝ × ℝ ↦ Real.sign (z.1 - z.2)) :=
    sign_measurable.comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private theorem int_comparison {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsProbabilityMeasure ρ] {x y : A → ℝ} (hx : Measurable x) (hy : Measurable y)
    {m : ℝ → ℝ} (hm : Measurable m) (hb : ∀ t, |m t| ≤ 1) :
    Integrable (fun z ↦ Real.sign (x z - y z) * m (x z)) ρ := by
  refine Integrable.of_bound
    ((sign_measurable.comp (hx.sub hy)).mul (hm.comp hx)).aestronglyMeasurable 1
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases Real.sign_apply_eq (x z - y z) with h | h | h <;> simp [h, hb]

theorem bondScore_abs_le (x : ℝ) : |bondScore P x| ≤ 1 := by
  unfold bondScore
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  refine .of_forall fun y ↦ ?_
  rcases Real.sign_apply_eq (x - y) with h | h | h <;> simp [h]

private theorem integral_comparison (m : ℝ → ℝ) (hm : Measurable m) (hb : ∀ x, |m x| ≤ 1) :
    (∫ x, ∫ y, (Real.sign (x - y) * m x + Real.sign (y - x) * m y) ∂P ∂P) =
      2 * ∫ x, bondScore P x * m x ∂P := by
  let f := fun x y ↦ Real.sign (x - y) * m x
  have hf : Integrable (Function.uncurry f) (P.prod P) :=
    int_comparison _ measurable_fst measurable_snd hm hb
  have he (x : ℝ) : (∫ y, (f x y + f y x) ∂P) = (∫ y, f x y ∂P) + ∫ y, f y x ∂P :=
    integral_add (int_comparison _ measurable_const measurable_id hm hb)
      (int_comparison _ measurable_id measurable_const hm hb)
  change (∫ x, ∫ y, (f x y + f y x) ∂P ∂P) = _
  simp_rw [he]
  have hl : Integrable (fun x ↦ ∫ y, f x y ∂P) P := hf.integral_prod_left
  have hr : Integrable (fun x ↦ ∫ y, f y x ∂P) P := hf.integral_prod_right
  rw [integral_add hl hr, ← integral_integral_swap hf, two_mul]
  simp only [f, integral_mul_const, bondScore]

theorem bondScore_centered : (∫ x, bondScore P x ∂P) = 0 := by
  have h := integral_comparison P (fun _ ↦ 1) measurable_const (by simp)
  have he (x y : ℝ) : Real.sign (x - y) + Real.sign (y - x) = 0 := by
    rw [show y - x = -(x - y) by ring, Real.sign_neg, add_neg_cancel]
  simp only [mul_one, he, integral_zero] at h
  linarith

/-- Two separated tails of positive mass supply the fresh-copy hypothesis even when
the law has no moments. -/
theorem separation_of_tails {p δ a b : ℝ} (hgap : a + 2 * δ ≤ b)
    (hl : p ≤ ∫ y, if y ≤ a then (1 : ℝ) else 0 ∂P)
    (hr : p ≤ ∫ y, if b ≤ y then (1 : ℝ) else 0 ∂P) (x : ℝ) :
    p ≤ ∫ y, if δ ≤ |x - y| then (1 : ℝ) else 0 ∂P := by
  have hm : Measurable (fun y : ℝ ↦ if δ ≤ |x - y| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const
      ((show Continuous (fun y : ℝ ↦ |x - y|) by fun_prop).measurable))
      measurable_const measurable_const
  have hi := Integrable.of_bound (μ := P) hm.aestronglyMeasurable 1
    (.of_forall fun y ↦ by split <;> simp)
  rcases le_total (a + δ) x with hx | hx
  · refine hl.trans (integral_mono_of_nonneg (.of_forall fun y ↦ by
      change 0 ≤ if y ≤ a then (1 : ℝ) else 0
      split <;> norm_num) hi (.of_forall fun y ↦ ?_))
    dsimp only; split_ifs <;> linarith [le_abs_self (x - y)]
  refine hr.trans (integral_mono_of_nonneg (.of_forall fun y ↦ by
    change 0 ≤ if b ≤ y then (1 : ℝ) else 0
    split <;> norm_num) hi (.of_forall fun y ↦ ?_))
  dsimp only; split_ifs <;> linarith [neg_le_abs (x - y)]

/-- The terminal estimate for arbitrary probability laws. Independent copies are integrated
against the same law. No first or higher moment of that law is assumed. -/
theorem terminalResponse_integral (w : BondPrior) {p δ θ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hθ : 0 ≤ θ) (hsep : ∀ x : ℝ, p ≤ ∫ y, if δ ≤ |x - y| then (1 : ℝ) else 0 ∂P) :
    responseConstant p δ * min 1 θ * (∫ x, (1 - w.mean (θ * x) ^ 2) ∂P) ≤
      ∫ x, bondScore P x * w.mean (θ * x) ∂P := by
  let m := fun x ↦ w.mean (θ * x)
  let f := fun x y ↦ Real.sign (x - y) * m x
  have hm : Measurable m := by unfold m BondPrior.mean; fun_prop
  have hb (x : ℝ) : |m x| ≤ 1 := abs_le.mpr (w.mean_mem _)
  have hv (x : ℝ) : 0 ≤ 1 - m x ^ 2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hb x)
    nlinarith
  let a := min 1 θ * min 1 δ
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 :=
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) zero_le_one).trans
      (by simp)
  have hrow (x : ℝ) : p * a * (1 - m x ^ 2) ≤
      4 * ∫ y, (f x y + f y x) ∂P := by
    let far := fun y ↦ if δ ≤ |x - y| then (1 : ℝ) else 0
    have hi : Integrable (fun y ↦ f x y + f y x) P :=
      (int_comparison P measurable_const measurable_id hm hb).add
        (int_comparison P measurable_id measurable_const hm hb)
    calc
      _ ≤ (a * (1 - m x ^ 2)) * ∫ y, far y ∂P := by
        rw [mul_comm _ (∫ y, far y ∂P), mul_assoc p a]
        exact mul_le_mul_of_nonneg_right (hsep _) (mul_nonneg ha (hv x))
      _ ≤ _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun y ↦
          mul_nonneg (mul_nonneg ha (hv x)) (by unfold far; split <;> norm_num))
          (hi.const_mul 4) (.of_forall fun y ↦ ?_)
        have hgap : far y * a ≤ 2 * (θ * |x - y|) := by
          unfold far
          split
          next hj =>
            rw [one_mul]
            have hd : a ≤ θ * |x - y| :=
              mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans hj) (by positivity) hθ
            linarith only [hd, ha]
          next => rw [zero_mul]; positivity
        have hfar : 0 ≤ far y ∧ far y ≤ 1 := by unfold far; split <;> norm_num
        have h := w.signed_response (mul_nonneg hfar.1 ha)
          ((mul_le_mul_of_nonneg_right hfar.2 ha).trans (by simpa using ha')) hgap
        change a * (1 - m x ^ 2) * far y ≤ 4 * (f x y + f y x)
        unfold f m
        rw [show y - x = -(x - y) by ring, Real.sign_neg]
        linarith only [h]
  have hi : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2 + f z.2 z.1) (P.prod P) :=
    (int_comparison _ measurable_fst measurable_snd hm hb).add
      (int_comparison _ measurable_snd measurable_fst hm hb)
  have h := integral_mono_of_nonneg
    (.of_forall fun x ↦ mul_nonneg (mul_nonneg hp.le ha) (hv x))
    (hi.integral_prod_left.const_mul 4) (.of_forall hrow)
  change (∫ x, p * a * (1 - m x ^ 2) ∂P) ≤
    ∫ x, 4 * (∫ y, (f x y + f y x) ∂P) ∂P at h
  unfold f at h
  rw [integral_const_mul, integral_const_mul, integral_comparison P m hm hb] at h
  unfold responseConstant
  unfold a m at h
  linarith only [h]

end GeneralLaw

/-- Consequences of the uniform block estimate. The two coordinates of the filter are
independent, so this includes every relative growth rate of inverse temperature and size.
The estimate itself is an input. -/
theorem roughOrder_of_bound (Q : ℝ → ℕ → ℝ) (n : ℕ → ℝ) {C : ℝ}
    (hn : Tendsto n atTop atTop) (hle : ∀ β L, Q β L ≤ 1)
    (hbound : ∀ᶠ z : ℝ × ℕ in atTop ×ˢ atTop,
      1 - Q z.1 z.2 ≤ C * (n z.2 ^ (-(1 / 2 : ℝ)) + Real.log z.1 ^ (-(1 / 4 : ℝ)))) :
    Tendsto (fun z : ℝ × ℕ ↦ Q z.1 z.2) (atTop ×ˢ atTop) (𝓝 1) ∧
      ∀ᶠ β in atTop, 0 < liminf (Q β) atTop := by
  have hv : Tendsto (fun z : ℝ × ℕ ↦ n z.2 ^ (-(1 / 2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp (hn.comp tendsto_snd)
  have ht : Tendsto (fun z : ℝ × ℕ ↦ Real.log z.1 ^ (-(1 / 4 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_fst)
  have hlim : Tendsto (fun z : ℝ × ℕ ↦ Q z.1 z.2) (atTop ×ˢ atTop) (𝓝 1) := by
    have hlow := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hv.add ht).const_mul C)
    simp only [add_zero, mul_zero, sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hbound.mono fun _ h ↦ sub_le_comm.mp h) (.of_forall fun z ↦ hle z.1 z.2)
  refine ⟨hlim, ?_⟩
  have he := hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [he.curry] with β hβ
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (hle β))
      (hβ.mono fun _ h ↦ le_of_lt h))


end StatMech.SpinGlass.PowerLaw
