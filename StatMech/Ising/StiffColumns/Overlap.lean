module

public import StatMech.Ising.StiffColumns.Decay
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Decay of correlations at a length `ℓ` bounds the mean squared overlap by `4 (1 + ℓ) / N`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset
namespace StatMech.StiffColumns

variable {N m : ℕ}

theorem measurable_mass (β : ℝ) (closed : Bool) (σ : Site N m → Bool) :
    Measurable fun J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ) ↦
      mass β closed J.1 J.2 σ := by
  refine measurable_exp.comp (Measurable.const_mul (Measurable.add ?_ ?_) β)
  · exact Finset.measurable_fun_sum _ fun x _ ↦ Finset.measurable_fun_sum _ fun y _ ↦ by fun_prop
  · refine Finset.measurable_fun_sum _ fun x _ ↦ Finset.measurable_fun_sum _ fun y _ ↦ ?_
    split_ifs <;> fun_prop

theorem measurable_corr (β : ℝ) (closed : Bool) (a b : Site N m) :
    Measurable fun J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ) ↦
      corr β closed J.1 J.2 a b := by
  simp_rw [corr_eq]
  exact (Finset.measurable_fun_sum _ fun σ _ ↦ measurable_mass β closed σ).inv.mul
    (Finset.measurable_fun_sum _ fun σ _ ↦ (measurable_mass β closed σ).mul_const _)

theorem integrable_abs_corr (β : ℝ) (closed : Bool) (a b : Site N m)
    (P : Measure ((Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ))) [IsProbabilityMeasure P] :
    Integrable (fun J ↦ |corr β closed J.1 J.2 a b|) P := by
  refine Integrable.of_bound (continuous_abs.measurable.comp
    (measurable_corr β closed a b)).aestronglyMeasurable 1 (.of_forall fun J ↦ ?_)
  rw [norm_eq_abs, abs_abs]
  exact abs_corr_le_one β closed J.1 J.2 a b

theorem inv_one_sub_exp_le {ℓ : ℝ} (hℓ : 0 < ℓ) : (1 - exp (-(1 / ℓ)))⁻¹ ≤ 1 + ℓ := by
  have h1 : 1 + 1 / ℓ ≤ exp (1 / ℓ) := by linarith [add_one_le_exp (1 / ℓ)]
  have h2 : exp (-(1 / ℓ)) ≤ (1 + 1 / ℓ)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) h1
  have h3 : (1 + 1 / ℓ)⁻¹ = 1 - (1 + ℓ)⁻¹ := by field_simp; ring
  rw [h3] at h2
  exact inv_le_of_inv_le₀ (by positivity) (by linarith)

theorem sum_exp_le_of_injOn {ι : Type*} (T : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f T) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : ∑ i ∈ T, exp (-((f i : ℝ) / ℓ)) ≤ 1 + ℓ := by
  classical
  have hr : exp (-(1 / ℓ)) < 1 := exp_lt_one_iff.2 (by simpa using hℓ)
  have h1 (n : ℕ) : exp (-((n : ℝ) / ℓ)) = exp (-(1 / ℓ)) ^ n := by
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [h1]
  rw [← sum_image (g := f) (f := fun n ↦ exp (-(1 / ℓ)) ^ n) hf]
  refine ((summable_geometric_of_lt_one (exp_pos _).le hr).sum_le_tsum _ fun n _ ↦
    by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (exp_pos _).le hr]
  exact inv_one_sub_exp_le hℓ

/-- The sum of `exp (-|x - x'| / ℓ)` over all columns `x'`. -/
theorem sum_exp_dist_le (x : Fin N) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∑ x' : Fin N, exp (-(|((x : ℕ) : ℝ) - (x' : ℕ)| / ℓ)) ≤ 2 * (1 + ℓ) := by
  classical
  rw [← sum_filter_add_sum_filter_not univ fun x' : Fin N ↦ (x' : ℕ) ≤ x]
  have h1 : ∑ x' ∈ univ.filter (fun x' : Fin N ↦ (x' : ℕ) ≤ x),
      exp (-(|((x : ℕ) : ℝ) - (x' : ℕ)| / ℓ)) ≤ 1 + ℓ := by
    refine (sum_congr rfl fun x' hx' ↦ ?_).trans_le (sum_exp_le_of_injOn
      (univ.filter fun x' : Fin N ↦ (x' : ℕ) ≤ x) (fun x' ↦ (x : ℕ) - x') ?_ hℓ)
    · have h : (x' : ℕ) ≤ x := (mem_filter.1 hx').2
      rw [Nat.cast_sub h, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]
    · intro p hp q hq h
      have hp' : (p : ℕ) ≤ x := (mem_filter.1 hp).2
      have hq' : (q : ℕ) ≤ x := (mem_filter.1 hq).2
      simp only at h
      exact Fin.ext (by omega)
  have h2 : ∑ x' ∈ univ.filter (fun x' : Fin N ↦ ¬ (x' : ℕ) ≤ x),
      exp (-(|((x : ℕ) : ℝ) - (x' : ℕ)| / ℓ)) ≤ 1 + ℓ := by
    refine (sum_congr rfl fun x' hx' ↦ ?_).trans_le (sum_exp_le_of_injOn
      (univ.filter fun x' : Fin N ↦ ¬ (x' : ℕ) ≤ x) (fun x' ↦ (x' : ℕ) - x) ?_ hℓ)
    · have h : (x : ℕ) ≤ x' := (not_le.1 (mem_filter.1 hx').2).le
      rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]
    · intro p hp q hq h
      have hp' := (mem_filter.1 hp).2
      have hq' := (mem_filter.1 hq).2
      simp only at h
      exact Fin.ext (by omega)
  linarith

theorem integral_overlapSq_le (β : ℝ) (closed : Bool) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (P : Measure ((Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ))) [IsProbabilityMeasure P]
    (h : ∀ a b : Site N m, ∫ J, |corr β closed J.1 J.2 a b| ∂P ≤
      2 * exp (-(|((a.1 : ℕ) : ℝ) - (b.1 : ℕ)| / ℓ))) :
    ∫ J, overlapSq β closed J.1 J.2 ∂P ≤ 4 * (1 + ℓ) / N := by
  have hc : (0 : ℝ) ≤ ((N * m : ℝ) ^ 2)⁻¹ := by positivity
  have hsum : ∑ a : Site N m, ∑ b : Site N m, 2 * exp (-(|((a.1 : ℕ) : ℝ) - (b.1 : ℕ)| / ℓ)) ≤
      N * m ^ 2 * (4 * (1 + ℓ)) := by
    have h1 (a : Site N m) : ∑ b : Site N m, 2 * exp (-(|((a.1 : ℕ) : ℝ) - (b.1 : ℕ)| / ℓ)) ≤
        m * (4 * (1 + ℓ)) := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [sum_exp_dist_le a.1 hℓ]
    refine (sum_le_sum fun a _ ↦ h1 a).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hint : Integrable (fun J ↦ ((N * m : ℝ) ^ 2)⁻¹ * ∑ a : Site N m, ∑ b : Site N m,
      |corr β closed J.1 J.2 a b|) P :=
    (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_abs_corr β closed a b P).const_mul _
  calc ∫ J, overlapSq β closed J.1 J.2 ∂P
      ≤ ∫ J, ((N * m : ℝ) ^ 2)⁻¹ * ∑ a : Site N m, ∑ b : Site N m,
          |corr β closed J.1 J.2 a b| ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun J ↦ ?_) hint (.of_forall fun J ↦ ?_)
        · exact mul_nonneg hc (sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sq_nonneg _)
        · refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_) hc
          rw [← sq_abs, sq]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_corr_le_one β closed J.1 J.2 a b)
    _ = ((N * m : ℝ) ^ 2)⁻¹ * ∑ a : Site N m, ∑ b : Site N m,
          ∫ J, |corr β closed J.1 J.2 a b| ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_abs_corr β closed a b P]
        congr 1
        exact sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦
          integrable_abs_corr β closed a b P
    _ ≤ ((N * m : ℝ) ^ 2)⁻¹ * (N * m ^ 2 * (4 * (1 + ℓ))) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ h a b).trans hsum) hc
    _ ≤ 4 * (1 + ℓ) / N := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [Nat.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, inv_zero, zero_mul]
          positivity
        · refine le_of_eq ?_
          have hN' : (N : ℝ) ≠ 0 := by positivity
          have hm' : (m : ℝ) ≠ 0 := by positivity
          field_simp

end StatMech.StiffColumns
