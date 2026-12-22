module

public import StatMech.Percolation.Excess.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Independent bits with exponential rates

The edge `e` is open with probability `1 - exp (-u e)`. Expectations over finitely many bits are
finite sums, `bitMean u g`. Their derivative in the rates is the mean change of `g` when one edge
is opened.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess

variable {V E E' : Type*} [Fintype E]

/-- The probability of the bits `ω` when `e` is open with probability `1 - exp (-u e)`. -/
def weight (u : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then 1 - Real.exp (-u e) else Real.exp (-u e)

/-- The expectation of `g` over independent bits of rates `u`. -/
def bitMean (u : E → ℝ) (g : (E → Bool) → ℝ) : ℝ := ∑ ω, weight u ω * g ω

theorem weight_nonneg {u : E → ℝ} (hu : 0 ≤ u) (ω : E → Bool) : 0 ≤ weight u ω := by
  refine prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu e)))
  · exact (Real.exp_pos _).le

theorem sum_weight (u : E → ℝ) : ∑ ω, weight u ω = 1 := by
  have h := (prod_univ_sum (fun _ : E ↦ (univ : Finset Bool))
    fun e b ↦ if b then 1 - Real.exp (-u e) else Real.exp (-u e)).symm
  rw [Fintype.piFinset_univ] at h
  refine h.trans (prod_eq_one fun e _ ↦ ?_)
  simp

theorem bitMean_const (u : E → ℝ) (c : ℝ) : bitMean u (fun _ ↦ c) = c := by
  rw [bitMean, ← sum_mul, sum_weight, one_mul]

theorem bitMean_le {u : E → ℝ} (hu : 0 ≤ u) {f g : (E → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    bitMean u f ≤ bitMean u g :=
  sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (weight_nonneg hu ω)

theorem bitMean_nonneg {u : E → ℝ} (hu : 0 ≤ u) {g : (E → Bool) → ℝ} (h : ∀ ω, 0 ≤ g ω) :
    0 ≤ bitMean u g := sum_nonneg fun ω _ ↦ mul_nonneg (weight_nonneg hu ω) (h ω)

theorem bitMean_add (u : E → ℝ) (f g : (E → Bool) → ℝ) :
    bitMean u (fun ω ↦ f ω + g ω) = bitMean u f + bitMean u g := by
  simp only [bitMean, mul_add, sum_add_distrib]

theorem bitMean_sub (u : E → ℝ) (f g : (E → Bool) → ℝ) :
    bitMean u (fun ω ↦ f ω - g ω) = bitMean u f - bitMean u g := by
  simp only [bitMean, mul_sub, sum_sub_distrib]

theorem one_sub_bitMean (u : E → ℝ) (g : (E → Bool) → ℝ) :
    1 - bitMean u g = bitMean u fun ω ↦ 1 - g ω := by rw [bitMean_sub, bitMean_const]

theorem bitMean_const_mul (u : E → ℝ) (c : ℝ) (g : (E → Bool) → ℝ) :
    bitMean u (fun ω ↦ c * g ω) = c * bitMean u g := by
  simp only [bitMean, mul_sum]
  exact sum_congr rfl fun ω _ ↦ mul_left_comm _ _ _

theorem bitMean_sum {ι : Type*} (s : Finset ι) (u : E → ℝ) (g : ι → (E → Bool) → ℝ) :
    bitMean u (fun ω ↦ ∑ i ∈ s, g i ω) = ∑ i ∈ s, bitMean u (g i) := by
  simp only [bitMean, mul_sum]
  exact sum_comm

/-! ### Agreement with product measures -/

theorem bitMean_eq_integral (u : E → ℝ≥0) (g : (E → Bool) → ℝ) :
    bitMean (fun e ↦ u e) g = ∫ ω, g ω ∂OAI.ProductCylinder.law fun e ↦ openProb (u e) := by
  unfold OAI.ProductCylinder.law
  rw [Measure.infinitePi_eq_pi, integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  change _ = (bernoulliMeasure true false (openProb (u e))).real {ω e}
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases ω e <;> simp [openProb, Bond.activation, unitInterval.coe_symm_eq]

/-- The bits seen through an injection of edges are independent with the corresponding rates. -/
theorem law_map_comp {E : Type*} {ι : E' → E} (hι : ι.Injective) (p : E → Set.Icc (0 : ℝ) 1) :
    (OAI.ProductCylinder.law p).map (fun ω e ↦ ω (ι e)) =
      OAI.ProductCylinder.law fun e ↦ p (ι e) := by
  unfold OAI.ProductCylinder.law
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  have h : (fun (ω : E → Bool) e ↦ ω (ι e)) ⁻¹' (s : Set E').pi t =
      ((s.map ⟨ι, hι⟩ : Finset E) : Set E).pi (Function.extend ι t fun _ ↦ Set.univ) := by
    ext ω
    simp [Set.mem_pi, hι.extend_apply]
  rw [h, Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet, prod_map]
  simp [hι.extend_apply]

theorem bitMean_comp [Fintype E'] {ι : E' → E} (hι : ι.Injective) (u : E → ℝ≥0)
    (F : (E' → Bool) → ℝ) :
    bitMean (fun e ↦ u e) (fun ω ↦ F fun e ↦ ω (ι e)) = bitMean (fun e ↦ u (ι e)) F := by
  rw [bitMean_eq_integral, bitMean_eq_integral, ← law_map_comp hι fun e ↦ openProb (u e),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]

/-- Harris's inequality for increasing functions of independent bits. -/
theorem harris {u : E → ℝ} (hu : 0 ≤ u) {f g : (E → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) : bitMean u f * bitMean u g ≤ bitMean u fun ω ↦ f ω * g ω := by
  lift u to E → ℝ≥0 using hu
  have h := OAI.FiniteAssociation.increasing (fun e ↦ openProb (u e)) f g hf hg
  unfold OAI.FiniteAssociation.mean OAI.FiniteAssociation.law at h
  rw [← Measure.infinitePi_eq_pi] at h
  simp only [bitMean_eq_integral]
  exact h

/-! ### Derivative in the rates -/

theorem openBonds_update [DecidableEq E] (ω : E → Bool) (e : E) :
    openBonds (Function.update ω e true) = insert e (openBonds ω) := by
  ext b
  by_cases h : b = e <;> simp [openBonds, Function.update_apply, h]

theorem openBonds_mono {ω ω' : E → Bool} (h : ω ≤ ω') : openBonds ω ⊆ openBonds ω' :=
  fun e he ↦ mem_filter.mpr ⟨mem_univ e, Bool.eq_true_of_true_le
    ((mem_filter.mp he).2 ▸ h e)⟩

omit [Fintype E] in
theorem le_update (ω : E → Bool) (e : E) : ω ≤ Function.update ω e true := by
  intro b
  by_cases h : b = e
  · subst h; rw [Function.update_self]; exact Bool.le_true _
  · rw [Function.update_of_ne h]

/-- Raising the rate of one edge changes a mean by the mean effect of opening that edge. -/
private theorem pair_sum (u : E → ℝ) (g : (E → Bool) → ℝ) (e : E) :
    ∑ ω : E → Bool, ((∏ b ∈ univ.erase e, if ω b then 1 - Real.exp (-u b) else Real.exp (-u b)) *
      if ω e then Real.exp (-u e) else -Real.exp (-u e)) * g ω =
    bitMean u fun ω ↦ g (Function.update ω e true) - g ω := by
  rw [← sub_eq_zero, bitMean, ← sum_sub_distrib]
  refine sum_involution (fun ω _ ↦ Function.update ω e (!ω e)) ?_ ?_ (fun _ _ ↦ mem_univ _) ?_
  · intro ω _
    have hp : ∏ b ∈ univ.erase e, (if Function.update ω e (!ω e) b then 1 - Real.exp (-u b)
        else Real.exp (-u b)) =
        ∏ b ∈ univ.erase e, if ω b then 1 - Real.exp (-u b) else Real.exp (-u b) :=
      prod_congr rfl fun b hb ↦ by rw [Function.update_of_ne (ne_of_mem_erase hb)]
    simp only [weight, ← mul_prod_erase univ _ (mem_univ e), hp, Function.update_self,
      Function.update_idem]
    cases h : ω e
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      ring
    · have : Function.update ω e true = ω := by rw [← h, Function.update_eq_self]
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, this]
      ring
  · intro ω _ _ h
    have := congrFun h e
    rw [Function.update_self] at this
    cases h : ω e <;> simp [h] at this
  · intro ω _
    simp

/-- The derivative of a mean along a line of rates, for a function that may itself vary. -/
theorem hasDerivAt_bitMean' (a v : E → ℝ) {g : ℝ → (E → Bool) → ℝ} {g' : (E → Bool) → ℝ} {s : ℝ}
    (hg : ∀ ω, HasDerivAt (fun s ↦ g s ω) (g' ω) s) :
    HasDerivAt (fun s ↦ bitMean (fun e ↦ a e + s * v e) (g s))
      (∑ e, v e * bitMean (fun e ↦ a e + s * v e)
          (fun ω ↦ g s (Function.update ω e true) - g s ω) +
        bitMean (fun e ↦ a e + s * v e) g') s := by
  have hw (ω : E → Bool) : HasDerivAt (fun s ↦ weight (fun e ↦ a e + s * v e) ω)
      (∑ e, (∏ b ∈ univ.erase e, if ω b then 1 - Real.exp (-(a b + s * v b))
        else Real.exp (-(a b + s * v b))) • (v e * if ω e then Real.exp (-(a e + s * v e))
          else -Real.exp (-(a e + s * v e)))) s := by
    unfold weight
    refine HasDerivAt.fun_finsetProd fun e _ ↦ ?_
    have h : HasDerivAt (fun s ↦ Real.exp (-(a e + s * v e)))
        (Real.exp (-(a e + s * v e)) * -(1 * v e)) s :=
      ((((hasDerivAt_id s).mul_const (v e)).const_add (a e)).neg).exp
    cases ω e
    · simp only [Bool.false_eq_true, ite_false]
      convert h using 1
      ring
    · simp only [ite_true]
      convert h.const_sub 1 using 1
      ring
  have h := HasDerivAt.fun_sum fun ω (_ : ω ∈ univ) ↦ (hw ω).mul (hg ω)
  refine h.congr_deriv ?_
  rw [sum_add_distrib]
  refine congrArg₂ _ ?_ rfl
  simp_rw [← pair_sum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Along a line of rates, the derivative of a mean is the sum over edges of the speed times the
mean effect of opening the edge. -/
theorem hasDerivAt_bitMean (a v : E → ℝ) (g : (E → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s ↦ bitMean (fun e ↦ a e + s * v e) g)
      (∑ e, v e * bitMean (fun e ↦ a e + s * v e)
        (fun ω ↦ g (Function.update ω e true) - g ω)) s := by
  have h := hasDerivAt_bitMean' a v (g := fun _ ↦ g) (g' := fun _ ↦ 0) (s := s)
    fun ω ↦ hasDerivAt_const s _
  rwa [bitMean_const, add_zero] at h

/-- A function on `[0, 1]` whose derivative is at least `c` grows by at least `c`. -/
theorem add_le_of_hasDerivAt {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, c ≤ f' s) : f 0 + c ≤ f 1 := by
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun s _ ↦ (hf s).continuousAt.continuousWithinAt) fun s _ ↦ hf s
  have := hc s ⟨hs.1.le, hs.2.le⟩
  rw [h, sub_zero, div_one] at this
  linarith

omit [Fintype E] in
theorem line_nonneg {a v : E → ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ fun e ↦ a e + s * v e :=
  fun e ↦ add_nonneg (ha e) (mul_nonneg hs (hv e))

/-- Larger rates give larger means of increasing functions. -/
theorem bitMean_mono_rates {u w : E → ℝ} (hu : 0 ≤ u) (huw : u ≤ w) {g : (E → Bool) → ℝ}
    (hg : Monotone g) : bitMean u g ≤ bitMean w g := by
  have h := add_le_of_hasDerivAt (c := 0) (hasDerivAt_bitMean u (w - u) g) fun s hs ↦
    sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (huw e)) <|
      bitMean_nonneg (line_nonneg hu (sub_nonneg.mpr huw) hs.1) fun ω ↦
        sub_nonneg.mpr (hg (le_update ω e))
  simpa using h

end StatMech.Excess
