module

public import StatMech.Percolation.Irregular.Contacts
public import StatMech.Percolation.Irregular.Choice

/-!
# Places without large clusters

An event that depends on a window of `W` points has a number of occurrences among `T` translates
that is close to its mean, by Chebyshev's inequality (`real_count_ge_le`, `real_count_le_le`). We
apply this twice. In an interval of `D` points usually a positive proportion of the points have a
large cluster in a window of a fixed radius, and most of these points have a much larger cluster in
a longer window. So the event `Few`, that an interval of `D` points has few points with a very large
cluster in the longer window, is unlikely (`real_few_le`), and it occurs at few places of a long
interval (`prob_dusty_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory ProbabilityTheory Filter Topology
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Hidden (prob prob_mono)
open Chain (richness meager)
open TwoClusters (seenFrom)
open Renorm (Local seenFrom_mem_rich real_seenFrom integral_seenFrom measurable_seenFrom
  seenFrom_seenFrom local_rich measurableSet_rich)

variable {K : ℕ → ℝ≥0} {W W' T : ℕ} {F : Config 1 → ℝ} {P : Config 1 → Prop}

/-! ### The number of occurrences of a local event -/

theorem Local.mono {α : Type*} {f : Config 1 → α} (hf : Local W f) (h : W ≤ W') : Local W' f :=
  fun ω ω' hω ↦ hf ω ω' (by
    have h' (ω : Config 1) : see 1 W ω = pull 0 (by omega : 0 + W ≤ W') (see 1 W' ω) := rfl
    rw [h', h', hω])

theorem integral_mul_eq_zero (hF : Local W F) (h₀ : ∫ ω, F ω ∂lineLaw K = 0) {s t : ℕ}
    (h : s + W ≤ t) : ∫ ω, F (seenFrom s ω) * F (seenFrom t ω) ∂lineLaw K = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, t = 1 * c + s := ⟨t - s, by omega⟩
  have hF' : Local c F := Local.mono hF (by omega)
  have h₁ : ∫ ω, F (seenFrom (0 * c) ω) * F (seenFrom (1 * c) ω) ∂lineLaw K = 0 := by
    have h₂ := ((hF'.iIndepFun K).indepFun (zero_ne_one (α := ℕ))).integral_fun_mul_eq_mul_integral
      (hF.measurable.comp (measurable_seenFrom _)).aestronglyMeasurable
      (hF.measurable.comp (measurable_seenFrom _)).aestronglyMeasurable
    refine h₂.trans ?_
    rw [integral_seenFrom K _ hF.measurable, h₀, zero_mul]
  rw [← h₁, ← integral_seenFrom K s (f := fun ω ↦ F (seenFrom (0 * c) ω) * F (seenFrom (1 * c) ω))
    ((hF.measurable.comp (measurable_seenFrom _)).mul (hF.measurable.comp (measurable_seenFrom _)))]
  simp only [seenFrom_seenFrom, zero_mul, zero_add]

theorem integral_sq_sum_le (hF : Local W F) (hb : ∀ ω, |F ω| ≤ 1)
    (h₀ : ∫ ω, F ω ∂lineLaw K = 0) (T : ℕ) :
    ∫ ω, (∑ t ∈ range T, F (seenFrom t ω)) ^ 2 ∂lineLaw K ≤ T * (2 * W) := by
  have hm (t : ℕ) : Measurable fun ω ↦ F (seenFrom t ω) :=
    hF.measurable.comp (measurable_seenFrom t)
  have hb' (s t : ℕ) (ω : Config 1) : |F (seenFrom s ω) * F (seenFrom t ω)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hi (s t : ℕ) : Integrable (fun ω ↦ F (seenFrom s ω) * F (seenFrom t ω)) (lineLaw K) :=
    .of_bound ((hm s).mul (hm t)).aestronglyMeasurable 1 (.of_forall fun ω ↦ hb' s t ω)
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hi s t]
  have key (s : ℕ) : ∫ ω, ∑ t ∈ range T, F (seenFrom s ω) * F (seenFrom t ω) ∂lineLaw K ≤
      2 * W := by
    rw [integral_finsetSum _ fun t _ ↦ hi s t]
    calc _ ≤ ∑ t ∈ range T, if s < t + W ∧ t < s + W then (1 : ℝ) else 0 := by
          refine sum_le_sum fun t _ ↦ ?_
          split_ifs with h
          · refine (integral_mono (hi s t) (integrable_const 1)
              fun ω ↦ (le_abs_self _).trans (hb' s t ω)).trans_eq (by simp)
          · rcases not_and_or.mp h with h | h
            · simp only [mul_comm (F (seenFrom s _))]
              exact (integral_mul_eq_zero hF h₀ (not_lt.mp h)).le
            · exact (integral_mul_eq_zero hF h₀ (not_lt.mp h)).le
      _ ≤ _ := by
          rw [sum_boole]
          have : #{t ∈ range T | s < t + W ∧ t < s + W} ≤ 2 * W := by
            refine (card_le_card (t := Ico (s + 1 - W) (s + W)) fun t ht ↦ ?_).trans ?_
            · have := (mem_filter.mp ht).2
              exact mem_Ico.mpr ⟨by omega, by omega⟩
            · rw [Nat.card_Ico]
              omega
          exact_mod_cast this
  refine (sum_le_sum fun s _ ↦ key s).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- **Chebyshev's inequality** for the translates of a local function with mean zero. -/
theorem real_sum_ge_le (hF : Local W F) (hb : ∀ ω, |F ω| ≤ 1) (h₀ : ∫ ω, F ω ∂lineLaw K = 0)
    (T : ℕ) {r : ℝ} (hr : 0 < r) : (lineLaw K).real {ω | r ≤ ∑ t ∈ range T, F (seenFrom t ω)} ≤
      T * (2 * W) / r ^ 2 := by
  have hm : Measurable fun ω ↦ ∑ t ∈ range T, F (seenFrom t ω) :=
    Finset.measurable_sum _ fun t _ ↦ hF.measurable.comp (measurable_seenFrom t)
  have hs (ω : Config 1) : |∑ t ∈ range T, F (seenFrom t ω)| ≤ T :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ ↦ hb _).trans_eq (by simp))
  have hi : Integrable (fun ω ↦ (∑ t ∈ range T, F (seenFrom t ω)) ^ 2) (lineLaw K) :=
    .of_bound (hm.pow_const 2).aestronglyMeasurable ((T : ℝ) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs ω) 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) (by positivity))
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg _) hi (r ^ 2)).trans
      (integral_sq_sum_le hF hb h₀ T))
  exact pow_le_pow_left₀ hr.le hω 2

/-- The indicator of a local event minus its probability. -/
def dev (K : ℕ → ℝ≥0) (P : Config 1 → Prop) (ω : Config 1) : ℝ :=
  (if P ω then 1 else 0) - (lineLaw K).real {ω | P ω}

theorem local_dev (hP : Local W P) : Local W (dev K P) := fun ω ω' h ↦ by
  simp only [dev, hP ω ω' h]

theorem abs_dev_le (ω : Config 1) : |dev K P ω| ≤ 1 := by
  have h₁ : 0 ≤ (lineLaw K).real {ω | P ω} := measureReal_nonneg
  have h₂ : (lineLaw K).real {ω | P ω} ≤ 1 := measureReal_le_one
  unfold dev
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem integral_dev (hP : Local W P) : ∫ ω, dev K P ω ∂lineLaw K = 0 := by
  have hm : MeasurableSet {ω | P ω} := hP.measurable.setOf
  have h (ω : Config 1) : (if P ω then (1 : ℝ) else 0) = {ω | P ω}.indicator 1 ω := by
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  simp only [dev, h]
  refine (integral_sub (f := {ω | P ω}.indicator (1 : Config 1 → ℝ))
    ((integrable_const (1 : ℝ)).indicator hm) (integrable_const _)).trans ?_
  rw [integral_indicator_one hm]
  simp

theorem sum_dev (ω : Config 1) (T : ℕ) : ∑ t ∈ range T, dev K P (seenFrom t ω) =
    #{t ∈ range T | P (seenFrom t ω)} - (lineLaw K).real {ω | P ω} * T := by
  simp only [dev, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]
  ring

/-- A local event does not occur much more often than expected. -/
theorem real_count_ge_le (hP : Local W P) (T : ℕ) {r : ℝ} (hr : 0 < r) :
    (lineLaw K).real {ω | (lineLaw K).real {ω | P ω} * T + r ≤
      #{t ∈ range T | P (seenFrom t ω)}} ≤ T * (2 * W) / r ^ 2 := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (real_sum_ge_le (local_dev hP) abs_dev_le (integral_dev hP) T hr)
  have hω : (lineLaw K).real {ω | P ω} * T + r ≤ #{t ∈ range T | P (seenFrom t ω)} := hω
  rw [Set.mem_ofPred_eq, sum_dev]
  linarith

/-- A local event does not occur much less often than expected. -/
theorem real_count_le_le (hP : Local W P) (T : ℕ) {r : ℝ} (hr : 0 < r) :
    (lineLaw K).real {ω | (#{t ∈ range T | P (seenFrom t ω)} : ℝ) ≤
      (lineLaw K).real {ω | P ω} * T - r} ≤ T * (2 * W) / r ^ 2 := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (real_sum_ge_le (F := fun ω ↦ -dev K P ω) (fun ω ω' h ↦ congrArg Neg.neg (local_dev hP ω ω' h))
      (fun ω ↦ by rw [abs_neg]; exact abs_dev_le ω)
      (by rw [integral_neg, integral_dev hP, neg_zero]) T hr)
  have hω : (#{t ∈ range T | P (seenFrom t ω)} : ℝ) ≤ (lineLaw K).real {ω | P ω} * T - r := hω
  rw [Set.mem_ofPred_eq, sum_neg_distrib, sum_dev]
  linarith

/-! ### Intervals with few points in very large clusters -/

variable {D Z M m L₀ m₀ N : ℕ}

/-- Less than `m` of the points `Z + 1, …, Z + D` have at least `M` points in their cluster in the
window of radius `Z`. -/
def Few (D Z M m : ℕ) (ω : Config 1) : Prop := #{i ∈ range D | ω ∈ Rich Z M ((i + Z : ℕ) + 1)} < m

theorem local_few : Local (D + 2 * Z + 1) (Few D Z M m) := fun ω ω' h ↦ by
  unfold Few
  congr! 3 with i hi
  have := mem_range.mp hi
  exact iff_of_eq
    (local_rich (R := Z) (n := M) (M := D + 2 * Z + 1) (x := i + Z) (by omega) (by omega) ω ω' h)

theorem real_poor_eq (K : ℕ → ℝ≥0) (x : ℕ) : (lineLaw K).real
    (Rich L₀ m₀ (x : ℤ) \ Rich Z M (x : ℤ)) = meager K L₀ m₀ Z M := by
  rw [meager, ← real_seenFrom K x ((measurableSet_rich L₀ m₀ 0).diff (measurableSet_rich Z M 0))]
  congr 1
  ext ω
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, seenFrom_mem_rich, zero_add]

/-- **Such intervals are unlikely.** -/
theorem real_few_le (hD : 0 < D) (hL : L₀ ≤ Z) (hϑ : 0 < richness K L₀ m₀)
    (hm : (m : ℝ) ≤ richness K L₀ m₀ / 4 * D) : (lineLaw K).real {ω | Few D Z M m ω} ≤
      8 * (2 * L₀ + 1) / (richness K L₀ m₀ ^ 2 * D) +
        4 / richness K L₀ m₀ * meager K L₀ m₀ Z M := by
  set ϑ := richness K L₀ m₀ with hϑdef
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let P (ω : Config 1) : Prop := ω ∈ Rich L₀ m₀ ((L₀ : ℤ) + 1)
  have hP : Local (2 * L₀ + 1) P := local_rich (x := L₀) le_rfl (by omega)
  have hp : (lineLaw K).real {ω | P ω} = ϑ := Renorm.real_rich K L₀ m₀ _
  have hs (ω : Config 1) (i : ℕ) : P (seenFrom i (seenFrom (Z - L₀) ω)) ↔
      ω ∈ Rich L₀ m₀ ((i + Z : ℕ) + 1) := by
    simp only [P, seenFrom_seenFrom, seenFrom_mem_rich]
    rw [show (L₀ : ℤ) + 1 + (i + (Z - L₀) : ℕ) = (i + Z : ℕ) + 1 by omega]
  let B (i : ℕ) : Set (Config 1) := Rich L₀ m₀ ((i + Z : ℕ) + 1) \ Rich Z M ((i + Z : ℕ) + 1)
  have hB (i : ℕ) : MeasurableSet (B i) :=
    (measurableSet_rich _ _ _).diff (measurableSet_rich _ _ _)
  have h₁ : (lineLaw K).real {ω | (#{i ∈ range D | P (seenFrom i (seenFrom (Z - L₀) ω))} : ℝ) ≤
      ϑ * D - ϑ / 2 * D} ≤ 8 * (2 * L₀ + 1) / (ϑ ^ 2 * D) := by
    have h := real_count_le_le (K := K) hP D (r := ϑ / 2 * D) (by positivity)
    rw [hp] at h
    have hm : MeasurableSet {ω | (#{i ∈ range D | P (seenFrom i ω)} : ℝ) ≤
        ϑ * D - ϑ / 2 * D} := by
      have h₂ : Measurable fun ω ↦ ∑ t ∈ range D, dev K P (seenFrom t ω) :=
        Finset.measurable_sum _ fun t _ ↦ (local_dev hP).measurable.comp (measurable_seenFrom t)
      have h₃ : {ω | (#{i ∈ range D | P (seenFrom i ω)} : ℝ) ≤ ϑ * D - ϑ / 2 * D} =
          {ω | ∑ t ∈ range D, dev K P (seenFrom t ω) ≤ -(ϑ / 2 * D)} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sum_dev, hp]
        constructor <;> intro h <;> linarith
      rw [h₃]
      exact measurableSet_le h₂ measurable_const
    refine (real_seenFrom K (Z - L₀) hm).trans_le (h.trans_eq ?_)
    push_cast
    field_simp
    ring
  have h₂ : (lineLaw K).real {ω | ϑ / 4 * D ≤ #{i ∈ range D | ω ∈ B i}} ≤
      4 / ϑ * meager K L₀ m₀ Z M := by
    let f (ω : Config 1) : ℝ := ∑ i ∈ range D, (B i).indicator 1 ω
    have hi (i : ℕ) : Integrable ((B i).indicator (1 : Config 1 → ℝ)) (lineLaw K) :=
      (integrable_const (1 : ℝ)).indicator (hB i)
    have hf (ω : Config 1) : f ω = #{i ∈ range D | ω ∈ B i} := by
      simp only [f, Set.indicator, Pi.one_apply, sum_boole]
    have h := mul_meas_ge_le_integral_of_nonneg (μ := lineLaw K) (f := f)
      (.of_forall fun ω ↦ sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (integrable_finsetSum _ fun i _ ↦ hi i) (ϑ / 4 * D)
    simp only [f] at h
    rw [integral_finsetSum _ fun i _ ↦ hi i] at h
    have h₃ (i : ℕ) : ∫ ω, (B i).indicator (1 : Config 1 → ℝ) ω ∂lineLaw K =
        meager K L₀ m₀ Z M := by
      rw [integral_indicator_one (hB i)]
      exact_mod_cast real_poor_eq K (i + Z + 1)
    simp only [h₃, sum_const, card_range, nsmul_eq_mul] at h
    simp only [← hf, f]
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (show 0 < ϑ / 4 * D by positivity)
    field_simp
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  have hω : #{i ∈ range D | ω ∈ Rich Z M ((i + Z : ℕ) + 1)} < m := hω
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, hs] at hno
  obtain ⟨h₃, h₄⟩ := hno
  have h₅ : #{i ∈ range D | ω ∈ Rich L₀ m₀ ((i + Z : ℕ) + 1)} ≤
      #{i ∈ range D | ω ∈ Rich Z M ((i + Z : ℕ) + 1)} + #{i ∈ range D | ω ∈ B i} := by
    refine (card_le_card fun i hi ↦ ?_).trans (card_union_le _ _)
    obtain ⟨h₅, h₆⟩ := mem_filter.mp hi
    by_cases h : ω ∈ Rich Z M ((i + Z : ℕ) + 1)
    · exact mem_union_left _ (mem_filter.mpr ⟨h₅, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₅, h₆, h⟩)
  have h₅ : ((#{i ∈ range D | ω ∈ Rich L₀ m₀ ((i + Z : ℕ) + 1)} : ℕ) : ℝ) ≤
      #{i ∈ range D | ω ∈ Rich Z M ((i + Z : ℕ) + 1)} + #{i ∈ range D | ω ∈ B i} := by
    exact_mod_cast h₅
  have h₆ : ((#{i ∈ range D | ω ∈ Rich Z M ((i + Z : ℕ) + 1)} : ℕ) : ℝ) < m := Nat.cast_lt.mpr hω
  linarith

end Travel
end StatMech.Excess
