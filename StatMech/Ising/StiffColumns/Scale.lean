module

public import StatMech.Ising.StiffColumns.GoodPairs

/-! A column with an unbounded random scale is stiff with a probability that does not depend on its
length. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset
namespace StatMech.StiffColumns

variable {m : ℕ}

/-- A law without an atom at `0` gives small mass to small intervals around `0`. -/
theorem exists_small_interval {κ : Measure ℝ} [IsProbabilityMeasure κ] (hκ : κ {0} = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, κ.real {z | |z| < δ} ≤ ρ := by
  obtain ⟨U, hU, hUo, hlt⟩ := Set.exists_isOpen_lt_of_lt ({0} : Set ℝ) (ENNReal.ofReal ρ)
    (by rw [hκ]; exact ENNReal.ofReal_pos.2 hρ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo 0 (hU rfl)
  refine ⟨δ, hδ, ?_⟩
  have h1 : {z : ℝ | |z| < δ} ⊆ U := fun z hz ↦ hball (by simpa [dist_eq_norm] using hz)
  exact ENNReal.toReal_le_of_le_ofReal hρ.le ((measure_mono h1).trans hlt.le)

scoped instance isProbabilityMeasure_scaledLaw (τ κ : Measure ℝ) [IsProbabilityMeasure τ]
    [IsProbabilityMeasure κ] (m : ℕ) : IsProbabilityMeasure (scaledLaw τ κ m) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- By Markov's inequality at most `ρ m` of the variables are small with probability one half. -/
theorem half_le_measureReal_few_small {κ : Measure ℝ} [IsProbabilityMeasure κ] {δ ρ : ℝ}
    (hρ : 0 < ρ) (hκ : κ.real {z | |z| < δ} ≤ ρ / 2) :
    1 / 2 ≤ (Measure.pi fun _ : Fin m ↦ κ).real
      {z | (#(univ.filter fun y ↦ |z y| < δ) : ℝ) ≤ ρ * m} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : {z : Fin 0 → ℝ | (#(univ.filter fun y ↦ |z y| < δ) : ℝ) ≤ ρ * (0 : ℕ)} =
        Set.univ := by
      ext z
      simp
    rw [h, probReal_univ]
    norm_num
  set P := Measure.pi fun _ : Fin m ↦ κ with hP
  let f : (Fin m → ℝ) → ℝ := fun z ↦ (#(univ.filter fun y ↦ |z y| < δ) : ℝ)
  have hset (y : Fin m) : MeasurableSet {z : Fin m → ℝ | |z y| < δ} :=
    measurableSet_lt (measurable_abs_eval y) measurable_const
  have hf : Measurable f := measurable_from_top.comp (measurable_card_filter _ hset)
  have hfe : f = fun z ↦ ∑ y, {z : Fin m → ℝ | |z y| < δ}.indicator (fun _ ↦ (1 : ℝ)) z := by
    funext z
    simp only [f, card_filter, Set.indicator_apply, Set.mem_ofPred_eq]
    push_cast
    rfl
  have hi (y : Fin m) : Integrable
      ({z : Fin m → ℝ | |z y| < δ}.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hset y)
  have hint : Integrable f P := by
    rw [hfe]
    exact integrable_finsetSum _ fun y _ ↦ hi y
  have hmean : ∫ z, f z ∂P ≤ m * (ρ / 2) := by
    rw [hfe, integral_finsetSum _ fun y _ ↦ hi y]
    calc ∑ y, ∫ z, {z : Fin m → ℝ | |z y| < δ}.indicator (fun _ ↦ (1 : ℝ)) z ∂P
        ≤ ∑ _y : Fin m, ρ / 2 := by
          refine sum_le_sum fun y _ ↦ ?_
          rw [integral_indicator_const _ (hset y), smul_eq_mul, mul_one]
          refine le_trans (le_of_eq ?_) hκ
          rw [measureReal_def, measureReal_def]
          congr 1
          exact (measurePreserving_eval (fun _ : Fin m ↦ κ) y).measure_preimage
            (measurableSet_lt continuous_abs.measurable measurable_const).nullMeasurableSet
      _ = m * (ρ / 2) := by simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z ↦ Nat.cast_nonneg _ : 0 ≤ᵐ[P] f) hint (ρ * m)
  have h1 : P.real {z | ρ * m ≤ f z} ≤ 1 / 2 := by
    have h2 : ρ * m * P.real {z | ρ * m ≤ f z} ≤ ρ * m * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h3 : MeasurableSet {z | f z ≤ ρ * m} := measurableSet_le hf measurable_const
  have h4 := probReal_compl_eq_one_sub (μ := P) h3
  have h5 : P.real {z | f z ≤ ρ * m}ᶜ ≤ P.real {z | ρ * m ≤ f z} :=
    measureReal_mono fun z hz ↦ (not_le.1 (show ¬ f z ≤ ρ * m from hz)).le
  change 1 / 2 ≤ P.real {z | f z ≤ ρ * m}
  linarith

/-- If the scale of a column is at least `s / δ`, its weak bonds have `|ζ| < δ`. -/
theorem le_stiffProb_scaledLaw {τ κ : Measure ℝ} [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    {s δ ρ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hρ : 0 < ρ) (hκ : κ.real {z | |z| < δ} ≤ ρ / 2)
    (closed : Bool) (m : ℕ) :
    τ.real (Set.Ici (s / δ)) / 2 ≤ stiffProb closed s ρ (scaledLaw τ κ m) := by
  set P := Measure.pi fun _ : Fin m ↦ κ with hP
  let Z : Set (Fin m → ℝ) := {z | (#(univ.filter fun y ↦ |z y| < δ) : ℝ) ≤ ρ * m}
  have hZ : 1 / 2 ≤ P.real Z := half_le_measureReal_few_small hρ hκ
  have hsub : Set.Ici (s / δ) ×ˢ Z ⊆
      (fun (p : ℝ × (Fin m → ℝ)) y ↦ p.1 * p.2 y) ⁻¹' {v | Stiff closed s ρ v} := by
    rintro ⟨S, z⟩ ⟨hS, hz⟩
    have hz' : (#(univ.filter fun y ↦ |z y| < δ) : ℝ) ≤ ρ * m := hz
    refine le_trans (Nat.cast_le.2 (card_le_card fun y hy ↦ ?_)) hz'
    have hy' : |S * z y| < s := (mem_filter.1 hy).2
    have hS' : s / δ ≤ S := hS
    have hS0 : 0 < S := (div_pos hs hδ).trans_le hS'
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [abs_mul, abs_of_pos hS0] at hy'
    by_contra hc
    have h1 : s ≤ S * δ := (div_le_iff₀ hδ).1 hS'
    have h2 : S * δ ≤ S * |z y| := mul_le_mul_of_nonneg_left (not_lt.1 hc) hS0.le
    linarith
  have hmap : stiffProb closed s ρ (scaledLaw τ κ m) = (τ.prod P).real
      ((fun (p : ℝ × (Fin m → ℝ)) y ↦ p.1 * p.2 y) ⁻¹' {v | Stiff closed s ρ v}) := by
    rw [stiffProb, scaledLaw, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) (measurableSet_stiff closed s ρ)]
  rw [hmap]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_prod_prod]
  have h0 : 0 ≤ τ.real (Set.Ici (s / δ)) := measureReal_nonneg
  nlinarith

end StatMech.StiffColumns
