module

public import StatMech.SpinGlass.PowerLaw.BondReplacement
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Replacing the selected bonds in a two-replica average

The telescoping step of the crossing estimate in Pei, *Power-law spin-glass order on
positive-density sets without moment assumptions*, following ChatGPT and Chan Tin Ping,
*Low-temperature order in one-dimensional spin glasses with power-law interactions*,
QRS revision df3c65a, §8.1.

The residual sample includes the selection indicators and the failed draws. On a
failure the unchanged bond is already in the weight and the new coefficient is zero.
The two laws with moment assumptions describe the successful branch only.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {S : Type*} [Fintype S] {F : S → S → ℝ}

/-- On an unselected edge both auxiliary laws give the original conditional average. -/
theorem bondPair_inactive (w : Weight S) (s : S → ℝ) (F : S → S → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ z, bondPair w s F (0 * z) ∂μ) = ReplicaVariance.pairMean w F := by
  have h : bondTilt w s 0 = w := by cases w; simp [bondTilt]
  simp [bondPair, h]

private theorem pair_bound (w : Weight S) (hF : ∀ i j, |F i j| ≤ 1) :
    |ReplicaVariance.pairMean w F| ≤ 1 := by
  have h {f : S → ℝ} (hf : ∀ i, |f i| ≤ 1) : |w.expect f| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (w.expect_const (-1 : ℝ)).symm.le.trans (w.expect_mono fun i ↦ (abs_le.mp (hf i)).1)
    · exact (w.expect_mono fun i ↦ (abs_le.mp (hf i)).2).trans (w.expect_const (1 : ℝ)).le
  exact h fun i ↦ h (hF i)

theorem measurable_pairMean {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → Weight S} (hw : ∀ i, Measurable fun ω ↦ (w ω).mass i) :
    Measurable fun ω ↦ ReplicaVariance.pairMean (w ω) F := by
  have ht : Measurable fun ω ↦ (w ω).total := measurable_sum _ fun i _ ↦ hw i
  have hp (i : S) : Measurable fun ω ↦ (w ω).prob i := ht.inv.mul (hw i)
  simp only [ReplicaVariance.pairMean, Weight.expect_prob]
  exact measurable_sum _ fun i _ ↦ (hp i).mul
    (measurable_sum _ fun j _ ↦ (hp j).mul_const (F i j))

theorem integrable_pairMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {w : Ω → Weight S} (hw : ∀ i, Measurable fun ω ↦ (w ω).mass i)
    (hF : ∀ i j, |F i j| ≤ 1) :
    Integrable (fun ω ↦ ReplicaVariance.pairMean (w ω) F) P := by
  exact Integrable.of_bound (measurable_pairMean hw).aestronglyMeasurable 1 <| .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact pair_bound _ hF

private theorem integrable_switch {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {w : Ω → Weight S} (hw : ∀ i, Measurable fun ω ↦ (w ω).mass i)
    {t : Ω → ℝ} (ht : Measurable t) (s : S → ℝ) (hF : ∀ i j, |F i j| ≤ 1) :
    Integrable (fun ω ↦ ∫ z, bondPair (w ω) s F (t ω * z) ∂μ) P := by
  let p (a : Ω × ℝ) := bondTilt (w a.1) s (t a.1 * a.2)
  have hm (i : S) : Measurable fun a ↦ (p a).mass i :=
    ((hw i).comp measurable_fst).mul
      ((((ht.comp measurable_fst).mul measurable_snd).mul_const (s i)).exp)
  exact (integrable_pairMean (P.prod μ) hm hF).integral_prod_left

/-- One bond with the same residual disorder, score and test on both sides.
Only the auxiliary multiplier law changes. The set `good` selects the active samples. -/
structure ReplacementStep (F : S → S → ℝ) (x y u M : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  prob : IsProbabilityMeasure P
  w : Ω → Weight S
  measurable_weight : ∀ i, Measurable fun ω ↦ (w ω).mass i
  good : Set Ω
  measurable_good : MeasurableSet good
  s : S → ℝ
  score : ∀ i, |s i| ≤ 1
  t : ℝ
  scale : |t| ≤ u
  μ : Measure ℝ
  ν : Measure ℝ
  probμ : IsProbabilityMeasure μ
  probν : IsProbabilityMeasure ν
  intμ : Integrable (fun z ↦ |z| ^ 3) μ
  intν : Integrable (fun z ↦ |z| ^ 3) ν
  first : (∫ z, z ∂μ) = ∫ z, z ∂ν
  second : (∫ z, z ^ 2 ∂μ) = ∫ z, z ^ 2 ∂ν
  third : (∫ z, |z| ^ 3 ∂μ) + (∫ z, |z| ^ 3 ∂ν) ≤ M
  left : x = ∫ ω, ∫ z, bondPair (w ω) s F (good.indicator (fun _ ↦ t) ω * z) ∂μ ∂P
  right : y = ∫ ω, ∫ z, bondPair (w ω) s F (good.indicator (fun _ ↦ t) ω * z) ∂ν ∂P

/-- Averaging a single switch costs at most the uniform cubic error. -/
theorem ReplacementStep.bound {x y u M : ℝ} (h : ReplacementStep F x y u M)
    (hF : ∀ i j, |F i j| ≤ 1) (hu : 0 ≤ u) (hM : 0 ≤ M) :
    |x - y| ≤ 32 * M * u ^ 3 := by
  let : MeasurableSpace h.Ω := h.space
  have hP := h.prob
  have hμ := h.probμ
  have hν := h.probν
  let t := h.good.indicator (fun _ ↦ h.t)
  have ht : Measurable t := measurable_const.indicator h.measurable_good
  have hi (μ : Measure ℝ) [IsProbabilityMeasure μ] :=
    integrable_switch h.P μ h.measurable_weight ht h.s hF
  rw [congrArg₂ (· - ·) h.left h.right, ← integral_sub (hi h.μ) (hi h.ν), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 32 * M * u ^ 3) ?_).trans (by simp)
  refine .of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  have ht' : |t ω| ≤ u := by
    by_cases hω : ω ∈ h.good
    · simpa only [t, Set.indicator_of_mem hω] using h.scale
    · simpa only [t, Set.indicator_of_notMem hω, abs_zero] using hu
  refine (bondPair_replacement (h.w ω) h.score hF (t ω) h.intμ h.intν h.first h.second).trans ?_
  calc
    _ ≤ 32 * |t ω| ^ 3 * M := mul_le_mul_of_nonneg_left h.third (by positivity)
    _ = 32 * M * |t ω| ^ 3 := mul_right_comm _ _ _
    _ ≤ 32 * M * u ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht' _) (by positivity)

/-- Successive hybrid expectations for the same finite two-replica test. Each edge
has its own residual probability space. Only the endpoints of adjacent steps must agree. -/
structure ReplacementChain (x y : ℝ) (n : ℕ) (u M : ℝ) : Prop where
  path : ∃ (S : Type) (_ : Fintype S) (F : S → S → ℝ) (f : ℕ → ℝ),
    (∀ i j, |F i j| ≤ 1) ∧ f 0 = x ∧ f n = y ∧
      ∀ i < n, Nonempty (ReplacementStep F (f i) (f (i + 1)) u M)

/-- Telescope the absolute costs over all candidate bonds, including masked failures. -/
theorem chain_bound {x y u M : ℝ} {n : ℕ} (h : ReplacementChain x y n u M)
    (hu : 0 ≤ u) (hM : 0 ≤ M) : x ≤ y + (32 * M) * ((n : ℝ) * u ^ 3) := by
  obtain ⟨S, _, F, f, hF, hx, hy, steps⟩ := h.path
  rw [← sub_le_iff_le_add', ← hx, ← hy, ← sum_range_sub' f n]
  calc
    _ ≤ ∑ _i ∈ range n, 32 * M * u ^ 3 := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨step⟩ := steps i (mem_range.mp hi)
      exact (le_abs_self _).trans (step.bound hF hu hM)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm]

end StatMech.SpinGlass.PowerLaw.Metric
