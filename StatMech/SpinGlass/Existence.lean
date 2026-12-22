module

public import StatMech.Analysis.Ergodic
public import StatMech.CMR.Tightness
public import StatMech.SpinGlass.Translation

/-!
# Existence of a stationary joint law

Take the joint law of the couplings and one Gibbs sample in a finite set with plus pins, translate
it by the elements of a window and average. The couplings keep their product law exactly, so the
averages are tight although the couplings are unbounded. If the finite set contains all translates
of a growing set, the averages satisfy the Gibbs specification there. If the windows have small
boundary, the averages are almost invariant. A weak limit has both properties.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function Filter
open scoped Topology BoundedContinuousFunction
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] [Countable ι] {D : Finset ι}

section Averaged

variable (D) (γ : Measure ℝ) [IsProbabilityMeasure γ] (β : ℝ)

/-- The average over `x` in the window `I` of the translates of the finite-volume law in `Λ`. -/
def averaged (I Λ : Finset ι) : Measure (Config D) :=
  ∑ x ∈ I, ENNReal.ofReal (#I : ℝ)⁻¹ • (seed D γ β Λ).map (shift x)

theorem integral_averaged (I Λ : Finset ι) {g : Config D → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ ω, |g ω| ≤ C) : ∫ ω, g ω ∂(averaged D γ β I Λ) =
      (#I : ℝ)⁻¹ * ∑ x ∈ I, ∫ ω, g (shift x ω) ∂(seed D γ β Λ) := by
  unfold averaged
  rw [integral_finsetSum_measure fun x _ ↦ (Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall hC)).smul_measure ENNReal.ofReal_ne_top, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)),
    smul_eq_mul, integral_map (measurable_shift x).aemeasurable hg.aestronglyMeasurable]

scoped instance (I Λ : Finset ι) : IsFiniteMeasure (averaged D γ β I Λ) := by
  refine ⟨?_⟩
  simp only [averaged, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top _ _)

variable {I Λ : Finset ι}

theorem isProbabilityMeasure_averaged (hI : I.Nonempty) :
    IsProbabilityMeasure (averaged D γ β I Λ) := by
  refine ⟨?_⟩
  have h := integral_averaged D γ β I Λ (g := fun _ ↦ 1) measurable_const (C := 1) (by simp)
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ, sum_const, nsmul_eq_mul] at h
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hI.card_pos.ne')] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

/-- Averaging translates keeps the law of the couplings. -/
theorem map_fst_averaged (hI : I.Nonempty) :
    (averaged D γ β I Λ).map Prod.fst = disorder D γ := by
  have := isProbabilityMeasure_averaged D γ β (Λ := Λ) hI
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have hm : Measurable g := g.continuous.measurable
  rw [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_averaged D γ β I Λ (g := fun ω ↦ g ω.1) (hm.comp measurable_fst) (C := ‖g‖)
      fun ω ↦ g.norm_coe_le_norm _]
  have h (x : ι) : ∫ ω, g (shift x ω).1 ∂(seed D γ β Λ) = ∫ J, g J ∂(disorder D γ) := by
    have hs : Measurable fun (J : ι × ↥D → ℝ) (e : ι × ↥D) ↦ J (e.1 + x, e.2) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply _
    rw [integral_seed D γ β Λ (g := fun ω ↦ g (shift x ω).1)
      (hm.comp (measurable_fst.comp (measurable_shift x))) (C := ‖g‖)
      fun ω ↦ g.norm_coe_le_norm _]
    conv_rhs => rw [← map_shift_disorder γ x, integral_map hs.aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun J ↦
      pinned_const (β := β) (Λ := Λ) (J := J) (τ := plus) (g fun e ↦ J (e.1 + x, e.2)))
  rw [sum_congr rfl fun x _ ↦ h x, sum_const, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hI.card_pos.ne') _

/-- The averaged law satisfies the specification in `Δ` when all translates of `Δ` fit in `Λ`. -/
theorem integral_averaged_resampled {Δ : Finset ι} (h : ∀ x ∈ I, ∀ y ∈ Δ, y + x ∈ Λ)
    (g : Config D →ᵇ ℝ) :
    ∫ ω, resampled β Δ g ω ∂(averaged D γ β I Λ) = ∫ ω, g ω ∂(averaged D γ β I Λ) := by
  have hb := g.norm_coe_le_norm
  rw [integral_averaged D γ β I Λ (continuous_resampled β Δ g.continuous).measurable
    (abs_resampled_le hb), integral_averaged D γ β I Λ g.continuous.measurable hb]
  congr 1
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [resampled_shift]
  exact integral_seed_resampled D γ β Λ (image_subset_iff.mpr (h x hx))
    (g.continuous.comp (continuous_shift x)) fun ω ↦ hb _

/-- The averaged law is almost invariant when the window has small boundary. -/
theorem abs_integral_averaged_shift_le (t : ι) (g : Config D →ᵇ ℝ) :
    |∫ ω, g (shift t ω) ∂(averaged D γ β I Λ) - ∫ ω, g ω ∂(averaged D γ β I Λ)| ≤
      ‖g‖ * Ergodic.boundaryRatio I t := by
  have hb := g.norm_coe_le_norm
  let G (x : ι) : ℝ := ∫ ω, g (shift x ω) ∂(seed D γ β Λ)
  have hG (x : ι) : |G x| ≤ ‖g‖ := by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ hb _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  rw [integral_averaged D γ β I Λ (g := fun ω ↦ g (shift t ω))
    (g.continuous.comp (continuous_shift t)).measurable fun ω ↦ hb _,
    integral_averaged D γ β I Λ g.continuous.measurable hb]
  simp only [shift_shift]
  have h1 : ∑ x ∈ I, G (t + x) = ∑ x ∈ I.image (· + t), G x := by
    rw [sum_image (add_left_injective t).injOn]
    exact sum_congr rfl fun x _ ↦ by rw [add_comm]
  have h2 (S T : Finset ι) : ∑ x ∈ S, G x = ∑ x ∈ S \ T, G x + ∑ x ∈ S ∩ T, G x := by
    rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
  have h3 (T : Finset ι) : |∑ x ∈ T, G x| ≤ #T * ‖g‖ :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ hG x).trans_eq (by simp))
  change |(#I : ℝ)⁻¹ * ∑ x ∈ I, G (t + x) - (#I : ℝ)⁻¹ * ∑ x ∈ I, G x| ≤ _
  rw [h1, ← mul_sub, h2 (I.image (· + t)) I, h2 I (I.image (· + t)), inter_comm I,
    add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h3 _) (h3 _)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  unfold Ergodic.boundaryRatio
  ring

end Averaged

variable {γ : Measure ℝ} [IsProbabilityMeasure γ]

/-- **Existence.** Let the sites form a countable abelian group with finite windows of
asymptotically small boundary, for example `ℤ^d`. For independent couplings with any common law and
at every inverse temperature, some joint law of the couplings and one spin configuration satisfies
the Gibbs specification and is invariant under translations. -/
theorem exists_stationary (D : Finset ι) (γ : Measure ℝ) [IsProbabilityMeasure γ] (β : ℝ)
    {I : ℕ → Finset ι} (hI : Ergodic.IsFinsetFoelner I atTop) :
    ∃ ν : ProbabilityMeasure (Config D), IsGibbs γ β (ν : Measure (Config D)) ∧
      IsStationary (ν : Measure (Config D)) := by
  obtain ⟨W, hW⟩ := (atTop : Filter (Finset ι)).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp hI.nonempty
  let J (n : ℕ) : Finset ι := I (n + N)
  have hJ (n : ℕ) : (J n).Nonempty := hN _ (Nat.le_add_left _ _)
  let Λ (n : ℕ) : Finset ι := (W n ×ˢ J n).image fun z ↦ z.1 + z.2
  let ρ (n : ℕ) : ProbabilityMeasure (Config D) :=
    ⟨averaged D γ β (J n) (Λ n), isProbabilityMeasure_averaged D γ β (hJ n)⟩
  let π : ProbabilityMeasure (ι × ↥D → ℝ) := ⟨disorder D γ, inferInstance⟩
  have hρ (n : ℕ) : (ρ n : Measure (Config D)).map Prod.fst = disorder D γ :=
    map_fst_averaged D γ β (hJ n)
  obtain ⟨ν, φ, hφ, hw, hπ⟩ := CMR.weak_subsequence_of_local_disorder (M := ι → Bool) ρ π
    fun s ↦ .of_forall fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        ← Measure.map_map s.measurable_restrict measurable_fst, hρ]
      rfl
  have hlim (g : Config D →ᵇ ℝ) : Tendsto (fun n ↦ ∫ ω, g ω ∂(ρ (φ n) : Measure (Config D)))
      atTop (𝓝 (∫ ω, g ω ∂(ν : Measure (Config D)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g
  refine ⟨ν, .of_integral ?_ fun Δ g ↦ ?_, fun t ↦ ?_⟩
  · have h := congrArg ProbabilityMeasure.toMeasure hπ
    rw [ProbabilityMeasure.toMeasure_map] at h
    exact h
  · let r : Config D →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (resampled β Δ g)
      (continuous_resampled β Δ g.continuous) ‖g‖ (abs_resampled_le g.norm_coe_le_norm)
    refine tendsto_nhds_unique_of_eventuallyEq (hlim r) (hlim g) ?_
    filter_upwards [(hW.comp hφ.tendsto_atTop).eventually_ge_atTop Δ] with n hn
    refine integral_averaged_resampled D γ β (fun x hx y hy ↦ ?_) g
    exact mem_image.mpr ⟨(y, x), mem_product.mpr ⟨hn hy, hx⟩, rfl⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    rw [integral_map (measurable_shift t).aemeasurable g.continuous.aestronglyMeasurable]
    let s : Config D →ᵇ ℝ := g.compContinuous ⟨shift t, continuous_shift t⟩
    have h0 : Tendsto (fun n ↦ ‖g‖ * Ergodic.boundaryRatio (J (φ n)) t) atTop (𝓝 0) := by
      have := ((hI.boundary t).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)).const_mul ‖g‖
      rwa [mul_zero] at this
    have h1 := (hlim s).sub (hlim g)
    have h2 : Tendsto (fun n ↦ ∫ ω, s ω ∂(ρ (φ n) : Measure (Config D)) -
        ∫ ω, g ω ∂(ρ (φ n) : Measure (Config D))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ abs_integral_averaged_shift_le D γ β t g) h0
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

end StatMech.SpinGlass
