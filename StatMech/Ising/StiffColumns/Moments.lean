module

public import StatMech.Ising.StiffColumns.Defs
public import Mathlib.Probability.Moments.SubGaussian

/-! Two tail bounds for independent sub-Gaussian couplings: the sum of their moduli, and their sum
with given signs. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset
namespace StatMech.StiffColumns

variable {m : ℕ}

theorem integrable_exp_abs {A : ℝ≥0} {ν : Measure ℝ} (h : HasSubgaussianMGF id (A ^ 2) ν)
    (t : ℝ) : Integrable (fun x ↦ exp (t * |x|)) ν := by
  refine ((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, id, norm_eq_abs, abs_exp]
  rcases abs_choice x with hx | hx <;> rw [hx]
  · linarith [exp_pos (-t * x)]
  · rw [mul_neg, ← neg_mul]
    linarith [exp_pos (t * x)]

theorem integral_exp_abs_le {A : ℝ≥0} (hA : 0 < A) {ν : Measure ℝ}
    (h : HasSubgaussianMGF id (A ^ 2) ν) : ∫ x, exp ((A : ℝ)⁻¹ * |x|) ∂ν ≤ exp 2 := by
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have h1 (t : ℝ) (ht : t ^ 2 = ((A : ℝ)⁻¹) ^ 2) : ∫ x, exp (t * x) ∂ν ≤ exp (1 / 2) := by
    refine (h.mgf_le t).trans_eq ?_
    rw [ht]
    congr 1
    push_cast
    field_simp
  have h2 : (2 : ℝ) ≤ exp (3 / 2) := by linarith [add_one_le_exp (3 / 2 : ℝ)]
  calc ∫ x, exp ((A : ℝ)⁻¹ * |x|) ∂ν
      ≤ ∫ x, (exp ((A : ℝ)⁻¹ * x) + exp (-(A : ℝ)⁻¹ * x)) ∂ν := by
        refine integral_mono (integrable_exp_abs h _)
          ((h.integrable_exp_mul _).add (h.integrable_exp_mul _)) fun x ↦ ?_
        simp only
        rcases abs_choice x with hx | hx <;> rw [hx]
        · linarith [exp_pos (-(A : ℝ)⁻¹ * x)]
        · rw [mul_neg, ← neg_mul]
          linarith [exp_pos ((A : ℝ)⁻¹ * x)]
    _ = ∫ x, exp ((A : ℝ)⁻¹ * x) ∂ν + ∫ x, exp (-(A : ℝ)⁻¹ * x) ∂ν :=
        integral_add (h.integrable_exp_mul _) (h.integrable_exp_mul _)
    _ ≤ exp (1 / 2) + exp (1 / 2) := add_le_add (h1 _ rfl) (h1 _ (neg_sq _))
    _ = 2 * exp (1 / 2) := by ring
    _ ≤ exp (3 / 2) * exp (1 / 2) := by gcongr
    _ = exp 2 := by rw [← exp_add]; norm_num

/-- The sum of the moduli of `m` couplings exceeds `3 A m` with probability at most `e^(-m)`. -/
theorem measureReal_sum_abs_gt {A : ℝ≥0} (hA : 0 < A) (ν : Fin m → Measure ℝ)
    [∀ y, IsProbabilityMeasure (ν y)] (h : ∀ y, HasSubgaussianMGF id (A ^ 2) (ν y)) :
    (Measure.pi ν).real {x | ¬ ∑ y, |x y| ≤ 3 * A * m} ≤ exp (-m) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  let f : (Fin m → ℝ) → ℝ := fun x ↦ ∏ y, exp ((A : ℝ)⁻¹ * |x y|)
  have hint : Integrable f (Measure.pi ν) :=
    Integrable.fintype_prod (f := fun _ x ↦ exp ((A : ℝ)⁻¹ * |x|)) fun y ↦
      integrable_exp_abs (h y) _
  have h1 : ∫ x, f x ∂Measure.pi ν ≤ exp (2 * m) := by
    calc ∫ x, f x ∂Measure.pi ν = ∏ y, ∫ x, exp ((A : ℝ)⁻¹ * |x|) ∂ν y :=
          integral_fintype_prod_eq_prod fun _ x ↦ exp ((A : ℝ)⁻¹ * |x|)
      _ ≤ ∏ _y : Fin m, exp 2 := prod_le_prod₀
          (fun y _ ↦ integral_nonneg fun _ ↦ (exp_pos _).le) fun y _ ↦ integral_exp_abs_le hA (h y)
      _ = exp (2 * m) := by simp [← exp_nat_mul, mul_comm]
  have h2 := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le) hint (exp (3 * m))
  have h3 : (Measure.pi ν).real {x | ¬ ∑ y, |x y| ≤ 3 * A * m} ≤
      (Measure.pi ν).real {x | exp (3 * m) ≤ f x} := by
    refine measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, f, ← exp_sum, ← mul_sum, exp_le_exp] at hx ⊢
    rw [le_inv_mul_iff₀ hA']
    linarith
  refine h3.trans ?_
  have h4 : exp (-m) = exp (2 * m) / exp (3 * m) := by rw [← exp_sub]; congr 1; ring
  rw [h4, le_div_iff₀ (exp_pos _), mul_comm]
  exact h2.trans h1

/-- The tail of a sum of `m` independent couplings with given signs. -/
theorem measureReal_abs_sum_gt {A : ℝ≥0} {β v : ℝ} (hβ : 0 < β) (hv : 0 ≤ v)
    (ν : Fin m → Measure ℝ) [∀ y, IsProbabilityMeasure (ν y)]
    (h : ∀ y, HasSubgaussianMGF id (A ^ 2) (ν y)) (c : Fin m → ℝ) (hc : ∀ y, |c y| = 1) :
    (Measure.pi ν).real {x | ¬ |β * ∑ y, x y * c y| ≤ v} ≤
      2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2))) := by
  have key (c : Fin m → ℝ) (hc : ∀ y, |c y| = 1) :
      (Measure.pi ν).real {x | v / β ≤ ∑ y, c y * x y} ≤
        exp (-(v / β) ^ 2 / (2 * (m * A ^ 2))) := by
    have hind : iIndepFun (fun y (x : Fin m → ℝ) ↦ c y * x y) (Measure.pi ν) :=
      iIndepFun_pi (X := fun y x ↦ c y * x) fun y ↦ by fun_prop
    have hsub (y : Fin m) : HasSubgaussianMGF (fun x : Fin m → ℝ ↦ c y * x y) (A ^ 2)
        (Measure.pi ν) := by
      have h1 : HasSubgaussianMGF (fun x : Fin m → ℝ ↦ x y) (A ^ 2) (Measure.pi ν) := by
        rw [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply y).aemeasurable,
          (measurePreserving_eval ν y).map_eq]
        exact h y
      rcases eq_or_eq_neg_of_abs_eq (hc y) with e | e
      · simpa [e] using h1
      · refine h1.neg.congr (.of_forall fun x ↦ ?_)
        simp [e]
    have h4 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ)
      (fun y _ ↦ hsub y) (div_nonneg hv hβ.le)
    simpa using h4
  have h1 := key c hc
  have h2 := key (fun y ↦ -c y) fun y ↦ by rw [abs_neg, hc]
  have h3 : {x : Fin m → ℝ | ¬ |β * ∑ y, x y * c y| ≤ v} ⊆
      {x | v / β ≤ ∑ y, c y * x y} ∪ {x | v / β ≤ ∑ y, -c y * x y} := by
    intro x hx
    have e1 : ∑ y, -c y * x y = -∑ y, x y * c y := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    have e2 : ∑ y, c y * x y = ∑ y, x y * c y := sum_congr rfl fun y _ ↦ mul_comm _ _
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_union, e1, e2, div_le_iff₀ hβ] at hx ⊢
    rcases lt_abs.1 hx with hx | hx
    · left; linarith
    · right; linarith
  calc _ ≤ _ := measureReal_mono h3
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end StatMech.StiffColumns
