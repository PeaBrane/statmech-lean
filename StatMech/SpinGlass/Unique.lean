module

public import StatMech.SpinGlass.Cube
public import StatMech.SpinGlass.Specification
public import StatMech.SpinGlass.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniqueness of the stationary law and the rate of convergence

A stationary law that satisfies the Gibbs specification gives a local test the same mean as its
spatial average. Conditioning on the couplings and on the spins outside a cube, this mean is within
the worst pinned deviation of a deterministic number that depends only on the cube. Letting the
cube grow, two such laws agree on every local test, so they are equal.

The conclusion concerns the joint law of the couplings and one spin sample. It does not say that
the Gibbs measure at fixed couplings is unique, and it says nothing about two replicas.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function Filter
open StatMech.LogConcave
open scoped Topology
namespace StatMech.SpinGlass

section Stationary

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] [Countable ι] {D : Finset ι}
  {γ : Measure ℝ} [IsProbabilityMeasure γ] {β : ℝ} {ν : Measure (Config D)}
  {f : Config D → ℝ} {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ} {I Λ : Finset ι}

omit [Countable ι] in
theorem IsGibbs.isProbabilityMeasure (h : IsGibbs γ β ν) : IsProbabilityMeasure ν := by
  constructor
  have h1 := congrArg (fun μ : Measure (ι × ↥D → ℝ) ↦ μ Set.univ) h.marginal
  simpa [Measure.map_apply measurable_fst .univ] using h1

omit [DecidableEq ι] in
/-- A stationary law gives spatial averages the mean of the observable. -/
theorem IsStationary.integral_average (hs : IsStationary ν) [IsProbabilityMeasure ν]
    (hf : IsTest f B S M K) (hI : I.Nonempty) :
    ∫ ω, average f I ω ∂ν = ∫ ω, f ω ∂ν := by
  have hc := hf.continuous
  have h1 (x : ι) : ∫ ω, f (shift x ω) ∂ν = ∫ ω, f ω ∂ν := by
    conv_rhs => rw [← hs x]
    rw [integral_map (measurable_shift x).aemeasurable hc.aestronglyMeasurable]
  have h2 (x : ι) : Integrable (fun ω ↦ f (shift x ω)) ν :=
    .of_bound (hc.comp (continuous_shift x)).aestronglyMeasurable M
      (.of_forall fun ω ↦ hf.bound _)
  unfold average
  rw [integral_const_mul, integral_finsetSum _ fun x _ ↦ h2 x, sum_congr rfl fun x _ ↦ h1 x,
    sum_const, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hI.card_pos.ne') _

/-- The mean of a test under a stationary Gibbs law is within the worst pinned deviation of any
number `c`. -/
theorem IsGibbs.abs_integral_sub_le (h : IsGibbs γ β ν) (hs : IsStationary ν)
    (hf : IsTest f B S M K) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty) (c : ℝ) :
    |∫ ω, f ω ∂ν - c| ≤
      ∫ J, ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ ∂(disorder D γ) := by
  have := h.isProbabilityMeasure
  have hA : Measurable (average f I) := (hf.continuous_average I).measurable
  have hb (ω : Config D) : |(|average f I ω - c|)| ≤ M + |c| := by
    rw [abs_abs]
    exact hf.abs_dev_le I c ω
  have hAi : Integrable (average f I) ν :=
    .of_bound hA.aestronglyMeasurable M (.of_forall (hf.abs_average_le I))
  have hY := hf.integrable_iSup_dev (γ := γ) hI β c
  rw [← h.marginal] at hY ⊢
  rw [← hs.integral_average hf hI0, integral_map measurable_fst.aemeasurable
    hY.aestronglyMeasurable]
  calc
    _ = |∫ ω, (average f I ω - c) ∂ν| := by
      rw [integral_sub hAi (integrable_const c), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, |average f I ω - c| ∂ν := abs_integral_le_integral_abs
    _ = ∫ ω, resampled β Λ (fun ω ↦ |average f I ω - c|) ω ∂ν :=
      (h.integral_resampled Λ (by fun_prop) hb).symm
    _ ≤ _ := by
      refine integral_mono ?_ (hY.comp_measurable measurable_fst) fun ω ↦
        le_ciSup (bddAbove_pinned hb) ω.2
      exact .of_bound (continuous_resampled β Λ (by
        have := hf.continuous_average I; fun_prop)).aestronglyMeasurable (M + |c|)
        (.of_forall (abs_resampled_le hb))

end Stationary

variable {d : ℕ} {D : Finset (Fin d → ℤ)} {γ : Measure ℝ} [IsProbabilityMeasure γ] {β s : ℝ}

/-- **Uniqueness from concentration.** Suppose that for every local test the averages over the
translates that fit in a cube of side `L` are, under the worst boundary, within `C / L ^ s` of some
deterministic number, with `s > 0` and `C` independent of `L`. Then at most one stationary joint law
of the couplings and one spin configuration satisfies the Gibbs specification. This does not say
that the Gibbs measure at fixed couplings is unique. -/
theorem IsGibbs.unique_of_rate (hd : 0 < d) (hs0 : 0 < s)
    (H : ∀ {f : Config D → ℝ} {B S M K}, IsTest f B S M K → ∃ C : ℝ, ∀ L : ℕ, 0 < L →
      2 * ∑ y ∈ S, size y ≤ L → ∃ c : ℝ, ∫ J, ⨆ τ, pinned β (cube d L)
        (fun ω ↦ |average f (anchors S L) ω - c|) J τ ∂(disorder D γ) ≤ C / (L : ℝ) ^ s)
    {ν ν' : Measure (Config D)} (h : IsGibbs γ β ν) (hs : IsStationary ν) (h' : IsGibbs γ β ν')
    (hs' : IsStationary ν') : ν = ν' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine ext_of_localLipschitz fun f hf ↦ ?_
  obtain ⟨B, S, M, K, hf⟩ := hf.exists_isTest
  obtain ⟨C, hC⟩ := H hf
  have hev : ∀ᶠ L : ℕ in atTop, |∫ ω, f ω ∂ν - ∫ ω, f ω ∂ν'| ≤ 2 * C / (L : ℝ) ^ s := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * ∑ y ∈ S, size y)] with L h0 h1
    obtain ⟨c, hdev⟩ := hC L h0 h1
    have hI := anchors_nonempty hd h0 h1
    have e1 := (h.abs_integral_sub_le hs hf (IsTest.anchors_mem S L) hI c).trans hdev
    have e2 := (h'.abs_integral_sub_le hs' hf (IsTest.anchors_mem S L) hI c).trans hdev
    rw [abs_sub_comm] at e2
    refine (abs_sub_le _ c _).trans ((add_le_add e1 e2).trans_eq ?_)
    ring
  have hlim : Tendsto (fun L : ℕ ↦ 2 * C / (L : ℝ) ^ s) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim hev))

end StatMech.SpinGlass
