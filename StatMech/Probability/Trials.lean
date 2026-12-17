module

public import OAI.Probability.CriticalZ3.TrialCounts

/-! Variance and failure bounds for indicator families with nonpositive pairwise covariances.
The individual success probabilities may be different. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Classical OAI
namespace StatMech.Trials

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem count_variance_le (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (c : I → ℝ)
    (hc : ∀ i, μ.real (A i) = c i)
    (hpair : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ c i * c j) :
    variance (TrialCounts.count A) μ ≤ ∑ i, c i := by
  let X (i : I) : Ω → ℝ := (A i).indicator (fun _ => (1 : ℝ))
  have hX (i : I) : MemLp (X i) 2 μ := (memLp_const (1 : ℝ)).indicator (hA i).nullMeasurableSet
  have hcov (i j : I) : covariance (X i) (X j) μ ≤ if i = j then c i else 0 := by
    have hprod : X i * X j = (A i ∩ A j).indicator (fun _ => (1 : ℝ)) :=
      TrialCounts.indicator_product (A i) (A j)
    rw [covariance_eq_sub (hX i) (hX j), hprod,
      TrialCounts.indicator_mean μ _ ((hA i).inter (hA j))]
    change μ.real (A i ∩ A j) -
      (∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂μ) *
      (∫ ω, (A j).indicator (fun _ => (1 : ℝ)) ω ∂μ) ≤ _
    rw [TrialCounts.indicator_mean μ _ (hA i), TrialCounts.indicator_mean μ _ (hA j), hc i, hc j]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, Set.inter_self, hc]
      nlinarith [sq_nonneg (c i)]
    · simp only [hij, ite_false]
      linarith [hpair i j hij]
  have he : TrialCounts.count A = ∑ i, X i := by ext ω; simp [TrialCounts.count, X]
  rw [he, variance_sum hX]
  calc
    _ ≤ ∑ i : I, ∑ j : I, if i = j then c i else 0 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcov i j))
    _ = ∑ i, c i := by simp

/-- If no trial succeeds well, either few succeed or many succeed badly. -/
theorem no_good_probability (A B : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i)) (c : I → ℝ) {γ τ : ℝ} (hcpos : 0 < ∑ i, c i) (hτ : 0 < τ)
    (hc : ∀ i, μ.real (A i) = c i)
    (hpair : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ c i * c j)
    (hbad : ∀ i, μ.real (B i) ≤ c i * γ / τ) :
    μ.real {ω | ∀ i, ω ∈ A i → ω ∈ B i} ≤ 4 / (∑ i, c i) + 2 * γ / τ := by
  set a := ∑ i, c i
  have hm : (∫ ω, TrialCounts.count A ω ∂μ) = a := by
    rw [TrialCounts.count_mean μ A hA]
    simp only [hc, a]
  have hs := ShellEstimates.success_count_bound μ (TrialCounts.count A)
    (TrialCounts.count_memLp μ A hA) hcpos hm (count_variance_le μ A hA c hc hpair)
  have hbmean : (∫ ω, TrialCounts.count B ω ∂μ) ≤ a * γ / τ := by
    rw [TrialCounts.count_mean μ B hB]
    calc
      _ ≤ ∑ i : I, c i * γ / τ := Finset.sum_le_sum (fun i _ => hbad i)
      _ = a * γ / τ := by simp only [a, Finset.sum_div, Finset.sum_mul]
  have hb := ShellEstimates.bad_count_bound μ (TrialCounts.count B)
    ((TrialCounts.count_memLp μ B hB).integrable (by norm_num)) (TrialCounts.count_nonneg B)
    hcpos hτ hbmean
  have hsub : {ω | ∀ i, ω ∈ A i → ω ∈ B i} ⊆
      {ω | TrialCounts.count A ω < a / 2} ∪ {ω | a / 2 ≤ TrialCounts.count B ω} := by
    intro ω hω
    by_cases hs : TrialCounts.count A ω < a / 2
    · exact Or.inl hs
    · apply Or.inr
      apply (le_of_not_gt hs).trans
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : ω ∈ A i
      · simp [Set.indicator, hi, hω i hi]
      · simp only [Set.indicator, hi, ite_false]
        split_ifs <;> norm_num
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hs hb))

end StatMech.Trials
