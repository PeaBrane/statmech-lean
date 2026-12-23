module

public import StatMech.Percolation.CutCount.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Riemann sums for a logarithmic singularity

The averages of `log ∑ (2 - 2 cos (π j_i / n))` over `j ∈ {0, …, n - 1}^d` converge to the integral
`entropy d`. The summand at `j = 0` is `log 0 = 0`. An average is the integral of a step function,
and the step functions are dominated by an integrable sum of one-dimensional logarithms.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace StatMech.CutCount.TreeRiemann

/-- Lebesgue measure on the unit interval. -/
def unitMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

theorem unitMeasure_eq : unitMeasure = volume.restrict (Set.Ico 0 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ico

scoped instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

variable {d : ℕ}

/-- Lebesgue measure on the unit cube. -/
abbrev cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ unitMeasure

theorem restrict_Icc : volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) = cubeMeasure d := by
  rw [volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc,
    Measure.restrict_pi_pi]
  rfl

theorem ae_mem_Ioo : ∀ᵐ x ∂cubeMeasure d, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact Measure.tendsto_eval_ae_ae.eventually h

/-- The logarithm of the Laplacian symbol. -/
def symbol (x : Fin d → ℝ) : ℝ := log (∑ i, (2 - 2 * cos (π * x i)))

theorem measurable_symbol : Measurable (symbol (d := d)) := by
  unfold symbol
  fun_prop

/-! ### Reflection -/

/-- The tent map of the unit interval. -/
def tent (x : ℝ) : ℝ := 1 - |1 - 2 * x|

theorem cos_tent (x : ℝ) : cos (π * tent x) = cos (2 * π * x) := by
  rw [tent]
  rcases abs_cases (1 - 2 * x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · congr 1
    ring
  · rw [show π * (1 - -(1 - 2 * x)) = 2 * π - 2 * π * x by ring, cos_two_pi_sub]

/-- The tent map preserves Lebesgue measure on the unit interval. -/
theorem measurePreserving_tent : MeasurePreserving tent unitMeasure unitMeasure := by
  have hm : Measurable tent := by unfold tent; fun_prop
  refine ⟨hm, ?_⟩
  have : IsFiniteMeasure (unitMeasure.map tent) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Ici _ _ fun a ↦ ?_
  rw [Measure.map_apply hm measurableSet_Ici, unitMeasure_eq,
    Measure.restrict_apply (hm measurableSet_Ici), Measure.restrict_apply measurableSet_Ici]
  have hmem (x : ℝ) : a ≤ tent x ↔ a / 2 ≤ x ∧ x ≤ 1 - a / 2 := by
    rw [tent, le_sub_comm, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rcases le_or_gt a 0 with ha | ha
  · have h1 : tent ⁻¹' Set.Ici a ∩ Set.Ico 0 1 = Set.Ico 0 1 := by
      refine Set.inter_eq_right.mpr fun x hx ↦ (hmem x).mpr ?_
      constructor <;> linarith [hx.1, hx.2]
    have h2 : Set.Ici a ∩ Set.Ico 0 1 = Set.Ico 0 1 :=
      Set.inter_eq_right.mpr fun x hx ↦ ha.trans hx.1
    rw [h1, h2]
  · have h1 : tent ⁻¹' Set.Ici a ∩ Set.Ico 0 1 = Set.Icc (a / 2) (1 - a / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, hmem, Set.mem_Ico, Set.mem_Icc]
      constructor
      · exact fun h ↦ h.1
      · exact fun h ↦ ⟨h, by linarith, by linarith⟩
    have h2 : Set.Ici a ∩ Set.Ico 0 1 = Set.Ico a 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · exact fun h ↦ ⟨h.1, h.2.2⟩
      · exact fun h ↦ ⟨h.1, ha.le.trans h.1, h.2⟩
    rw [h1, h2, Real.volume_Icc, Real.volume_Ico]
    congr 1
    ring

/-- The entropy as an integral over half a period in every coordinate. -/
theorem entropy_eq : entropy d = ∫ x, symbol x ∂cubeMeasure d := by
  have h := measurePreserving_pi (fun _ : Fin d ↦ unitMeasure) (fun _ ↦ unitMeasure)
    fun _ ↦ measurePreserving_tent
  have h1 : ∫ x, symbol x ∂cubeMeasure d =
      ∫ x : Fin d → ℝ, symbol (fun i ↦ tent (x i)) ∂cubeMeasure d := by
    have := integral_map (μ := cubeMeasure d) h.measurable.aemeasurable
      (measurable_symbol (d := d)).aestronglyMeasurable
    rwa [h.map_eq] at this
  rw [h1, entropy, restrict_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [symbol, cos_tent, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sum, mul_comm (d : ℝ)]

/-! ### Step functions -/

/-- The lower corner of the cell of the mesh `1 / n` that contains `x`. -/
def corner (n : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (⌊x i * n⌋₊ : ℝ) / n

theorem measurable_corner (n : ℕ) : Measurable (corner (d := d) n) := by
  refine Measurable.of_eval fun i ↦ ?_
  have : Measurable fun x : Fin d → ℝ ↦ ⌊x i * n⌋₊ := Measurable.nat_floor (by fun_prop)
  exact ((measurable_from_top (f := fun k : ℕ ↦ (k : ℝ))).comp this).div_const _

/-- The number of the cell of the unit interval that contains `x`. -/
def cell (n : ℕ) [NeZero n] (x : ℝ) : Fin n := Fin.ofNat n ⌊x * n⌋₊

theorem measurable_cell (n : ℕ) [NeZero n] : Measurable (cell n) :=
  (measurable_from_top (f := Fin.ofNat n)).comp (Measurable.nat_floor (by fun_prop))

theorem cell_val {n : ℕ} [NeZero n] {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (cell n x : ℕ) = ⌊x * n⌋₊ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine Nat.mod_eq_of_lt ((Nat.floor_lt (mul_nonneg hx.1 hn.le)).mpr ?_)
  nlinarith [hx.2]

/-- Every cell has measure `1 / n`. -/
theorem unitMeasure_cell {n : ℕ} [NeZero n] (k : Fin n) :
    unitMeasure (cell n ⁻¹' {k}) = ENNReal.ofReal (1 / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : cell n ⁻¹' {k} ∩ Set.Ico 0 1 = Set.Ico ((k : ℕ) / n : ℝ) (((k : ℕ) + 1) / n) := by
    ext x
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico (a := (_ / _)),
      div_le_iff₀ hn, lt_div_iff₀ hn]
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    constructor
    · rintro ⟨h, hx⟩
      rw [Fin.ext_iff, cell_val hx] at h
      exact (Nat.floor_eq_iff (mul_nonneg hx.1 hn.le)).mp h
    · intro h
      have h0 : 0 ≤ x * n := le_trans (Nat.cast_nonneg _) h.1
      have hx : x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨nonneg_of_mul_nonneg_left h0 hn, by nlinarith [h.2]⟩
      exact ⟨Fin.ext (by rw [cell_val hx]; exact (Nat.floor_eq_iff h0).mpr h), hx⟩
  rw [unitMeasure_eq, Measure.restrict_apply (measurable_cell n (measurableSet_singleton k)), h,
    Real.volume_Ico]
  congr 1
  ring

/-- An average over the points of a grid is the integral of a step function. -/
theorem integral_corner {n : ℕ} [NeZero n] (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f (corner n x) ∂cubeMeasure d =
      (∑ j : Fin d → Fin n, f fun i ↦ ((j i : ℕ) : ℝ) / n) / (n : ℝ) ^ d := by
  let Φ : (Fin d → ℝ) → Fin d → Fin n := fun x i ↦ cell n (x i)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦
    (measurable_cell n).comp (measurable_pi_apply (X := fun _ : Fin d ↦ ℝ) i)
  have h1 : ∫ x, f (corner n x) ∂cubeMeasure d =
      ∫ x, (fun j : Fin d → Fin n ↦ f fun i ↦ ((j i : ℕ) : ℝ) / n) (Φ x) ∂cubeMeasure d := by
    refine integral_congr_ae (ae_mem_Ioo.mono fun x hx ↦ ?_)
    simp only [Φ, cell_val (Set.Ioo_subset_Ico_self (hx _))]
    rfl
  have : IsFiniteMeasure ((cubeMeasure d).map Φ) := Measure.isFiniteMeasure_map _ _
  have h3 := integral_map (μ := cubeMeasure d) hΦ.aemeasurable (measurable_of_finite
    fun j : Fin d → Fin n ↦ f fun i ↦ ((j i : ℕ) : ℝ) / n).aestronglyMeasurable
  rw [h1, ← h3, integral_fintype .of_finite, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  have h2 : Φ ⁻¹' {j} = Set.univ.pi fun i ↦ cell n ⁻¹' {j i} := by
    ext x
    simp [Φ, funext_iff]
  rw [measureReal_def, Measure.map_apply hΦ (measurableSet_singleton j), h2, Measure.pi_pi]
  simp only [unitMeasure_cell, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-! ### Convergence -/

theorem sq_le_two_sub_cos {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (2 * y) ^ 2 ≤ 2 - 2 * cos (π * y) := by
  have h2 : 2 / π * (π * y / 2) ≤ sin (π * y / 2) :=
    mul_le_sin (by positivity) (by nlinarith [pi_pos])
  have h3 : 2 / π * (π * y / 2) = y := by field_simp
  have h4 : cos (π * y) = 1 - 2 * sin (π * y / 2) ^ 2 := by
    have h5 := cos_two_mul (π * y / 2)
    rw [cos_sq', show 2 * (π * y / 2) = π * y by ring] at h5
    linarith
  rw [h4]
  nlinarith

/-- An integrable bound for the step functions. -/
def bound (x : Fin d → ℝ) : ℝ := log (4 * d) + ∑ i, 2 * |log (x i)|

theorem integrable_bound : Integrable (bound (d := d)) (cubeMeasure d) := by
  have h : Integrable log unitMeasure :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.mono_set Set.Ioo_subset_Ioc_self
  refine (integrable_const _).add (integrable_finsetSum _ fun i _ ↦ ?_)
  exact (integrable_comp_eval (μ := fun _ : Fin d ↦ unitMeasure) (i := i) h.abs).const_mul 2

theorem abs_symbol_corner_le {x : Fin d → ℝ} (hd : 1 ≤ d) (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) : |symbol (corner n x)| ≤ bound x := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ log (4 * d) := log_nonneg (by linarith)
  have hsum : 0 ≤ ∑ i, 2 * |log (x i)| := sum_nonneg fun i _ ↦ by positivity
  have hterm (y : ℝ) : 0 ≤ 2 - 2 * cos (π * y) := by linarith [cos_le_one (π * y)]
  by_cases h0 : ∀ i, corner n x i = 0
  · have : symbol (corner n x) = 0 := by simp [symbol, h0]
    rw [this, abs_zero]
    exact add_nonneg hlog hsum
  obtain ⟨i, hi⟩ := not_forall.mp h0
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [corner] at hi
    · exact_mod_cast h
  have hxi := hx i
  have hk : (1 : ℝ) ≤ ⌊x i * n⌋₊ := by
    have : ⌊x i * n⌋₊ ≠ 0 := fun h ↦ hi (by simp [corner, h])
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h1 : x i ≤ 2 * corner n x i := by
    have := Nat.lt_floor_add_one (x i * n)
    rw [corner, ← mul_div_assoc, le_div_iff₀ hn]
    linarith
  have h2 : corner n x i ≤ 1 := by
    have := Nat.floor_le (mul_nonneg hxi.1.le hn.le)
    rw [corner, div_le_one hn]
    nlinarith [hxi.2]
  have h3 : x i ^ 2 ≤ ∑ i, (2 - 2 * cos (π * corner n x i)) :=
    calc x i ^ 2 ≤ (2 * corner n x i) ^ 2 := by gcongr; exact hxi.1.le
      _ ≤ 2 - 2 * cos (π * corner n x i) := sq_le_two_sub_cos (by linarith [hxi.1]) h2
      _ ≤ _ := single_le_sum (f := fun i ↦ 2 - 2 * cos (π * corner n x i))
        (fun i _ ↦ hterm _) (mem_univ i)
  have h4 : ∑ i, (2 - 2 * cos (π * corner n x i)) ≤ 4 * d := by
    calc _ ≤ ∑ _i : Fin d, (4 : ℝ) :=
          sum_le_sum fun i _ ↦ by linarith [neg_one_le_cos (π * corner n x i)]
      _ = 4 * d := by simp [mul_comm]
  have h5 : 0 < x i ^ 2 := pow_pos hxi.1 2
  have h6 : log (x i ^ 2) ≤ symbol (corner n x) := log_le_log h5 h3
  have h7 : symbol (corner n x) ≤ log (4 * d) := log_le_log (h5.trans_le h3) h4
  have h8 : 2 * |log (x i)| ≤ ∑ i, 2 * |log (x i)| :=
    single_le_sum (f := fun i ↦ 2 * |log (x i)|) (fun i _ ↦ by positivity) (mem_univ i)
  rw [log_pow, Nat.cast_ofNat] at h6
  rw [bound, abs_le]
  constructor <;> linarith [neg_abs_le (log (x i))]

theorem tendsto_symbol_corner {x : Fin d → ℝ} (hd : 1 ≤ d) (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ symbol (corner n x)) atTop (𝓝 (symbol x)) := by
  have h1 : Tendsto (fun n ↦ corner n x) atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i ↦
    (tendsto_nat_floor_mul_div_atTop (hx i).1.le).comp tendsto_natCast_atTop_atTop
  have h2 : ContinuousAt symbol x := by
    have hc : Continuous fun x : Fin d → ℝ ↦ ∑ i, (2 - 2 * cos (π * x i)) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.sub
        (continuous_const.mul (continuous_cos.comp (continuous_const.mul (continuous_apply i))))
    refine hc.continuousAt.log (ne_of_gt ?_)
    refine sum_pos (fun i _ ↦ ?_) ⟨⟨0, hd⟩, mem_univ _⟩
    have := sq_le_two_sub_cos (hx i).1.le (hx i).2.le
    have := (hx i).1
    nlinarith
  exact h2.tendsto.comp h1

/-- **Convergence of the Riemann sums.** -/
theorem tendsto_average (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (∑ j : Fin d → Fin n, symbol fun i ↦ ((j i : ℕ) : ℝ) / n) / (n : ℝ) ^ d)
      atTop (𝓝 (entropy d)) := by
  have h : Tendsto (fun n ↦ ∫ x, symbol (corner n x) ∂cubeMeasure d) atTop (𝓝 (entropy d)) := by
    rw [entropy_eq]
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (measurable_symbol.comp (measurable_corner n)).aestronglyMeasurable)
      integrable_bound (fun n ↦ ae_mem_Ioo.mono fun x hx ↦ ?_)
      (ae_mem_Ioo.mono fun x hx ↦ tendsto_symbol_corner hd hx)
    rw [norm_eq_abs]
    exact abs_symbol_corner_le hd hx n
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have : NeZero n := ⟨by lia⟩
  exact integral_corner symbol

end StatMech.CutCount.TreeRiemann
