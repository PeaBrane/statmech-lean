module

public import StatMech.Percolation.Excess.Bits
public import StatMech.Percolation.Excess.Clusters

/-!
# From Poisson edge numbers to independent bits

The support of a Poisson multigraph consists of independent open edges, so its mean excess is the
total rate minus the number of vertices plus the mean number of clusters of independent bits.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-! ### One Poisson variable -/

theorem hasSum_poisson_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ) * n) r := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  rw [mul_one] at h
  refine h.congr_fun fun n ↦ ?_
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp
  exact pow_succ' _ _

theorem integrable_poisson (r : ℝ≥0) : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa using (hasSum_poisson_mean r).summable

theorem integral_poisson (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  exact (hasSum_poisson_mean r).tsum_eq

/-- A Poisson number is nonzero with probability `1 - exp (-r)`. -/
theorem poisson_map_ne_zero (r : ℝ≥0) :
    (poissonMeasure r).map (fun n ↦ decide (n ≠ 0)) = bernoulliMeasure true false (openProb r) := by
  have h₀ : (poissonMeasure r).real {0} = Real.exp (-r) := by
    simp [poissonMeasure_real_singleton]
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change Measure.real _ _ = Measure.real _ _
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton b),
    bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
  cases b
  · have : (fun n : ℕ ↦ decide (n ≠ 0)) ⁻¹' {false} = {0} := by ext n; simp
    rw [this, h₀]
    simp [openProb, Bond.activation, unitInterval.coe_symm_eq]
  · have : (fun n : ℕ ↦ decide (n ≠ 0)) ⁻¹' {true} = {0}ᶜ := by ext n; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_singleton 0), h₀]
    simp [openProb, Bond.activation]

/-! ### The multigraph -/

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-- The bits that say which edges occur. -/
def bits (n : E → ℕ) (e : E) : Bool := decide (n e ≠ 0)

theorem openBonds_bits (n : E → ℕ) : openBonds (bits n) = support n := by
  ext e; simp [openBonds, bits, support]

theorem poissonLaw_map_bits (u : E → ℝ≥0) :
    (poissonLaw u).map bits = OAI.ProductCylinder.law fun e ↦ openProb (u e) := by
  unfold poissonLaw OAI.ProductCylinder.law
  rw [← Measure.infinitePi_eq_pi]
  refine (Measure.infinitePi_map_pi _ (f := fun _ (n : ℕ) ↦ decide (n ≠ 0))
    fun _ ↦ measurable_of_countable _).trans ?_
  simp only [poisson_map_ne_zero]

/-- A mean over the support of the Poisson multigraph is a mean over independent bits. -/
theorem integral_support (u : E → ℝ≥0) (F : Finset E → ℝ) :
    ∫ n, F (support n) ∂poissonLaw u = bitMean (fun e ↦ u e) fun ω ↦ F (openBonds ω) := by
  rw [bitMean_eq_integral, ← poissonLaw_map_bits,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [openBonds_bits]

omit [Fintype V] in
/-- The link probability of the Poisson multigraph is that of independent bits. -/
theorem linkProb_eq (u : E → ℝ≥0) (x y : V) : linkProb G u x y =
    bitMean (fun e ↦ u e) fun ω ↦ if G.Linked (openBonds ω) x y then 1 else 0 := by
  rw [← integral_support u fun A ↦ if G.Linked A x y then 1 else 0, linkProb,
    ← integral_indicator_one (Set.to_countable _).measurableSet]
  refine integral_congr_ae (.of_forall fun n ↦ ?_)
  simp [Set.indicator]

omit [Fintype V] in
theorem linkProb_mem_Icc (u : E → ℝ≥0) (x y : V) : linkProb G u x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

omit [Fintype V] in
/-- Link probabilities increase with the rates. -/
theorem linkProb_mono {u w : E → ℝ≥0} (h : u ≤ w) (x y : V) :
    linkProb G u x y ≤ linkProb G w x y := by
  rw [linkProb_eq, linkProb_eq]
  refine bitMean_mono_rates (fun e ↦ (u e).2) (fun e ↦ NNReal.coe_le_coe.mpr (h e)) fun ω ω' hω ↦ ?_
  split_ifs with h₁ h₂
  exacts [le_rfl, (h₂ (G.linked_mono _ (openBonds_mono hω) h₁)).elim, zero_le_one, le_rfl]

/-- The mean excess is the total rate, minus the number of vertices, plus the mean number of
clusters of independent bits. -/
theorem meanExcess_eq (u : E → ℝ≥0) : meanExcess G u = ∑ e, (u e : ℝ) - Fintype.card V +
    bitMean (fun e ↦ u e) fun ω ↦ (G.count (openBonds ω) : ℝ) := by
  have hi (e : E) : Integrable (fun n : E → ℕ ↦ (n e : ℝ)) (poissonLaw u) :=
    (measurePreserving_eval (fun e ↦ poissonMeasure (u e)) e).integrable_comp_of_integrable
      (integrable_poisson _)
  have hc : Integrable (fun n : E → ℕ ↦ (G.count (support n) : ℝ)) (poissonLaw u) := by
    refine Integrable.of_bound (C := Fintype.card V)
      (measurable_of_countable _).aestronglyMeasurable (.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le, ← G.count_empty]
    exact G.count_anti ∅ (empty_subset _)
  have hs : Integrable (fun n : E → ℕ ↦ ∑ e, (n e : ℝ) - Fintype.card V) (poissonLaw u) :=
    (integrable_finsetSum _ fun e _ ↦ hi e).sub (integrable_const _)
  unfold meanExcess excess
  rw [integral_add hs hc, integral_sub (integrable_finsetSum _ fun e _ ↦ hi e) (integrable_const _),
    integral_finsetSum _ fun e _ ↦ hi e, integral_support u fun A ↦ (G.count A : ℝ)]
  congr 2
  · refine sum_congr rfl fun e _ ↦ ?_
    refine Eq.trans ?_ (integral_poisson (u e))
    rw [← (measurePreserving_eval (fun e ↦ poissonMeasure (u e)) e).map_eq,
      integral_map (measurable_pi_apply e).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rfl
  · simp

/-! ### The excess of a fixed multigraph -/

/-- A graph without edges has excess zero. -/
theorem excess_zero : excess G 0 = 0 := by
  have : support (0 : E → ℕ) = ∅ := by simp [support]
  simp [excess, this, G.count_empty]

/-- Adding an edge raises the excess by one if its ends are already connected, and by zero
otherwise. With `excess_zero` this determines the excess. -/
theorem excess_add_edge (n : E → ℕ) (e : E) : excess G (n + Pi.single e 1) =
    excess G n + if G.Linked (support n) (G.src e) (G.dst e) then 1 else 0 := by
  have hs : support (n + Pi.single e 1) = insert e (support n) := by
    ext b
    by_cases h : b = e
    · subst h; simp [support]
    · simp [support, h]
  have hn : ∑ b, ((n + Pi.single e 1 : E → ℕ) b : ℝ) = ∑ b, (n b : ℝ) + 1 := by
    simp [sum_add_distrib, Pi.single_apply]
  have hc := G.count_insert (support n) e
  unfold excess
  rw [hs, hn, ← hc]
  split_ifs <;> push_cast <;> ring

theorem excess_nonneg (n : E → ℕ) : 0 ≤ excess G n := by
  have h := card_le_count_add G (support n)
  have h' : ((support n).card : ℝ) ≤ ∑ e, (n e : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, support, sum_filter]
    refine sum_le_sum fun e _ ↦ ?_
    split_ifs with he
    · exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr he)
    · exact Nat.cast_nonneg _
  have h : (Fintype.card V : ℝ) ≤ G.count (support n) + (support n).card := by exact_mod_cast h
  unfold excess
  linarith

theorem meanExcess_nonneg (u : E → ℝ≥0) : 0 ≤ meanExcess G u :=
  integral_nonneg fun n ↦ excess_nonneg G n

end StatMech.Excess
