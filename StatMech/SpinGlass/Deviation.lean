module

public import StatMech.SpinGlass.Pins
public import Mathlib.Analysis.Convex.Integral

/-!
# Spatial averages in a finite volume, with the worst boundary

Averages of a local test over translates inside a finite set concentrate around one deterministic
number, uniformly over the pins outside the set. The number of outer neighbors enters only through
the number of pin patterns, so the estimates are useful when the boundary is small compared with
the volume. All statements concern one spin sample. They say nothing about uniqueness of Gibbs
measures at fixed couplings and nothing about two samples drawn with the same couplings.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
namespace StatMech.SpinGlass.IsTest

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] [Countable ι] {D : Finset ι}
  {γ : Measure ℝ} [IsProbabilityMeasure γ] {f : Config D → ℝ} {B : Finset (ι × ↥D)}
  {S : Finset ι} {M K : ℝ} {I Λ : Finset ι} {p : ℝ → ℝ} {ρ : ℝ}

/-- The worst pinned deviation is an integrable function of the couplings. -/
theorem integrable_iSup_dev (h : IsTest f B S M K) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (β c : ℝ) :
    Integrable (fun J ↦ ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ) (disorder D γ) := by
  have hA : Measurable (average f I) := (h.continuous_average I).measurable
  refine integrable_iSup_pinned (U := Λ) (by fun_prop) (C := M + |c|) (fun ω ↦ ?_)
    fun J σ σ' hσ ↦ ?_
  · rw [abs_abs]
    exact h.abs_dev_le I c ω
  · rw [h.average_spins hI J σ σ' hσ]

/-- **Mean deviation with the worst boundary.** For independent even couplings of curvature `ρ > 0`,
the disorder mean of the largest pinned deviation is at most
`(b + 1) log 2 / t + t v / (2 |I|)` for every `t > 0`. Here `b` is the number of outer neighbors of
`Λ` and `v = |B| K² / ρ + |S|² M²`. The bound does not depend on the temperature. -/
theorem integral_iSup_dev_le (h : IsTest f B S M K) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty)
    (β : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ J, ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - center γ β Λ (average f I)|) J τ
        ∂(disorder D γ) ≤
      (#(outer D Λ) + 1) * Real.log 2 / t +
        t * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I) := by
  set v := #B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2
  set Y := fun J ↦ ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - center γ β Λ (average f I)|) J τ
  have hY : Integrable Y (disorder D γ) := h.integrable_iSup_dev hI β _
  have hb (J : ι × ↥D → ℝ) : |Y J| ≤ M + |center γ β Λ (average f I)| :=
    abs_iSup_pinned_le fun ω ↦ by
      rw [abs_abs]
      exact h.abs_dev_le I _ ω
  have hexp : Integrable (fun J ↦ Real.exp (t * Y J)) (disorder D γ) := by
    refine .of_bound (by fun_prop) (Real.exp (t * (M + |center γ β Λ (average f I)|)))
      (.of_forall fun J ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb J)) ht.le)
  have hj := convexOn_exp.map_integral_le (μ := disorder D γ) Real.continuous_exp.continuousOn
    isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _) (hY.const_mul t) hexp
  have h1 := hj.trans (h.integral_exp_iSup_le hp hρ hγ hI hI0 β ht.le)
  rw [integral_const_mul] at h1
  have h2 := (Real.le_log_iff_exp_le (by positivity)).mpr h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h2
  have h3 := div_le_div_of_nonneg_right h2 ht.le
  rw [mul_div_cancel_left₀ _ ht.ne'] at h3
  refine h3.trans_eq ?_
  change (_ + t ^ 2 * v / (2 * #I)) / t = _
  push_cast
  field_simp

/-- **Gaussian tail with the worst boundary.** Couplings are independent with an even law of
curvature `ρ > 0`. Let `v = |B| K² / ρ + |S|² M²` be positive. The probability of a deviation larger
than `u` from the deterministic center, under the pinned Gibbs law with the worst boundary chosen
after seeing the couplings, has disorder mean at most `2 ^ (b + 1) * exp (-|I| u² / (2 v))`, where
`b` is the number of outer neighbors of `Λ`. The bound does not depend on the temperature. -/
theorem integral_iSup_tail_le (h : IsTest f B S M K) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty)
    (β : ℝ) (hv : 0 < #B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) {u : ℝ} (hu : 0 < u) :
    Integrable (fun J ↦ ⨆ τ, pinned β Λ
      ({ω | u < |average f I ω - center γ β Λ (average f I)|}.indicator 1) J τ) (disorder D γ) ∧
    ∫ J, ⨆ τ, pinned β Λ
        ({ω | u < |average f I ω - center γ β Λ (average f I)|}.indicator 1) J τ
        ∂(disorder D γ) ≤
      2 ^ (#(outer D Λ) + 1) *
        Real.exp (-(#I * u ^ 2 / (2 * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2)))) := by
  set v := #B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2
  set c := center γ β Λ (average f I)
  have hn : (0 : ℝ) < #I := Nat.cast_pos.mpr hI0.card_pos
  have hA : Measurable (average f I) := (h.continuous_average I).measurable
  have hset : MeasurableSet {ω : Config D | u < |average f I ω - c|} :=
    measurableSet_lt measurable_const (by fun_prop)
  let g : Config D → ℝ := {ω | u < |average f I ω - c|}.indicator 1
  have hgm : Measurable g := measurable_one.indicator hset
  have hg0 (ω : Config D) : 0 ≤ g ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hg1 (ω : Config D) : |g ω| ≤ 1 := by
    rw [abs_of_nonneg (hg0 ω)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
  have hgs (J : ι × ↥D → ℝ) (σ σ' : ι → Bool) (hσ : ∀ x ∈ Λ, σ x = σ' x) :
      g (J, σ) = g (J, σ') := by
    simp only [g, Set.indicator, Set.mem_ofPred_eq, h.average_spins hI J σ σ' hσ, Pi.one_apply]
  refine ⟨integrable_iSup_pinned hgm hg1 hgs, ?_⟩
  let s := #I * u / v
  have hs : 0 < s := by positivity
  rw [pow_succ, mul_assoc]
  refine integral_iSup_pinned_le hgm hg0 hg1 hgs fun τ ↦ ?_
  have hle (ω : Config D) : g ω ≤ Real.exp (-(s * u)) * Real.exp (s * |average f I ω - c|) := by
    rw [← Real.exp_add]
    by_cases hω : u < |average f I ω - c|
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, hω, ite_true, Pi.one_apply]
      refine Real.one_le_exp ?_
      have := mul_lt_mul_of_pos_left hω hs
      linarith
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, hω, ite_false]
      exact (Real.exp_pos _).le
  have hexp (ω : Config D) : |Real.exp (s * |average f I ω - c|)| ≤ Real.exp (s * (M + |c|)) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.abs_dev_le I c ω) hs.le)
  have h1 : ∫ J, pinned β Λ g J τ ∂(disorder D γ) ≤ Real.exp (-(s * u)) *
      ∫ J, pinned β Λ (fun ω ↦ Real.exp (s * |average f I ω - c|)) J τ ∂(disorder D γ) := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_pinned hgm hg1)
      ((integrable_pinned (by fun_prop) hexp).const_mul _) fun J ↦ ?_
    beta_reduce
    rw [← pinned_const_mul]
    exact pinned_mono hle
  refine (h1.trans (mul_le_mul_of_nonneg_left (h.integral_cosh_le hp hρ hγ hI hI0 β τ s)
    (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  change -(s * u) + s ^ 2 * v / (2 * #I) = -(#I * u ^ 2 / (2 * v))
  simp only [s]
  field_simp
  ring

end StatMech.SpinGlass.IsTest
