module

public import StatMech.Ising.Chain.PressureLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pressure and magnetization

The magnetization is the derivative of the pressure in the field, from the right. Removing the
couplings `D` lowers the pressure by at least the total of `D` times the square of the magnetization
that remains.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin spin_zero)
open StatMech.IsingChain.VolumeGriffiths StatMech.IsingChain.VolumeEnergy
open StatMech.IsingChain.Volume StatMech.IsingChain.PressureLimit
namespace StatMech.IsingChain

variable {K D : ℕ → ℝ≥0}

namespace Pressure

/-- `log Z` with plus spins outside. -/
def logPlus (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) : ℝ := Real.log (partition K N (plusField K N h))

theorem full_shift (K : ℕ → ℝ≥0) (N : ℕ) (x y : ℝ) :
    full K N (plusField K N y) = fun σ ↦ full K N (plusField K N x) σ +
      (y - x) * ∑ i, spin (σ i) := by
  funext σ
  simp only [full, add_assoc, mul_sum, ← sum_add_distrib, ← add_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  unfold plusField
  ring

/-- The change of `log Z` between two fields is at least the change of the field times the sum of
the means of the spins in the first field. -/
theorem mul_sum_site_le (K : ℕ → ℝ≥0) (N : ℕ) (x y : ℝ) :
    (y - x) * ∑ i : Fin N, site K x N i ≤ logPlus K y N - logPlus K x N := by
  have h₁ := avg_le_log (full K N (plusField K N x)) fun σ ↦ (y - x) * ∑ i, spin (σ i)
  rw [avg_const_mul, avg_sum, ← full_shift] at h₁
  simp only [← site_eq]
  exact h₁

theorem slope_ge (hK : Summable K) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (y - x) * magnetization K x ≤ pressure K y - pressure K x := by
  refine ge_of_tendsto ((tendsto_log_plus hK (hx.trans h)).sub (tendsto_log_plus hK hx)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  change (y - x) * magnetization K x ≤ logPlus K y N / N - logPlus K x N / N
  rw [← _root_.sub_div, le_div_iff₀ hN']
  refine le_trans ?_ (mul_sum_site_le K N x y)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h)
  have h₁ := card_nsmul_le_sum univ (fun i : Fin N ↦ site K x N i) (magnetization K x)
    fun i _ ↦ magnetization_le_site hK hx i.2
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  linarith

/-- All but `2 n` spins of an interval have at most the mean of the middle spin of the interval with
`2 n + 1` points. -/
theorem sum_site_le (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) (N n : ℕ) :
    ∑ i : Fin N, site K h N i ≤ N * site K h (2 * n + 1) n + 2 * n := by
  rw [Fin.sum_univ_eq_sum_range (site K h N) N]
  have h₁ (i : ℕ) (hi : i ∈ range N) : site K h N i ≤ site K h (2 * n + 1) n +
      ((if i < n then 1 else 0) + if N ≤ i + n then 1 else 0) := by
    have hi' := mem_range.mp hi
    have h₂ := site_nonneg K hh (2 * n + 1) n
    have h₃ := site_le_one K h N i
    split_ifs with h₄ h₅ h₅
    · linarith
    · linarith
    · linarith
    · rw [add_zero, add_zero]
      exact site_anti hK hh (by omega) (by omega) (by omega)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_boole, sum_boole,
    two_mul (n : ℝ)]
  refine add_le_add le_rfl (add_le_add (Nat.cast_le.mpr ?_) (Nat.cast_le.mpr ?_))
  · refine (card_le_card (t := range n) fun i hi ↦ ?_).trans_eq (card_range n)
    exact mem_range.mpr (mem_filter.mp hi).2
  · refine (card_le_card (t := Ico (N - n) N) fun i hi ↦ ?_).trans ?_
    · have h₂ := mem_filter.mp hi
      have h₃ := mem_range.mp h₂.1
      exact mem_Ico.mpr ⟨by omega, h₃⟩
    · rw [Nat.card_Ico]
      omega

theorem slope_le (hK : Summable K) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    pressure K y - pressure K x ≤ (y - x) * magnetization K y := by
  have hy := hx.trans h
  have h₁ (n : ℕ) : pressure K y - pressure K x ≤ (y - x) * site K y (2 * n + 1) n := by
    have h₂ : Tendsto (fun N : ℕ ↦ (y - x) * (site K y (2 * n + 1) n + (2 * n : ℝ) / N)) atTop
        (𝓝 ((y - x) * site K y (2 * n + 1) n)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * n : ℝ)).const_add
        (site K y (2 * n + 1) n)).const_mul (y - x)
    refine le_of_tendsto_of_tendsto ((tendsto_log_plus hK hy).sub (tendsto_log_plus hK hx)) h₂ ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    change logPlus K y N / N - logPlus K x N / N ≤ _
    rw [← _root_.sub_div, div_le_iff₀ hN', mul_assoc, add_mul, div_mul_cancel₀ _ hN'.ne']
    have h₃ := mul_sum_site_le K N y x
    have h₄ := mul_le_mul_of_nonneg_left (sum_site_le hK hy N n) (sub_nonneg.mpr h)
    linarith
  have h₂ : Tendsto (fun n : ℕ ↦ (y - x) * site K y (2 * n + 1) n) atTop
      (𝓝 ((y - x) * magnetization K y)) := by
    have h₃ := tendsto_magnetization hK hy
    simp only [middle_eq] at h₃
    exact h₃.const_mul _
  exact ge_of_tendsto' h₂ h₁

theorem continuousOn_pressure (hK : Summable K) : ContinuousOn (pressure K) (Set.Ici 0) := by
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
  have h₁ {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : |pressure K y - pressure K x| ≤ y - x := by
    have h₂ := magnetization_mem hK hx
    have h₃ := magnetization_mem hK (hx.trans h)
    have h₄ := sub_nonneg.mpr h
    rw [abs_of_nonneg ((mul_nonneg h₄ h₂.1).trans (slope_ge hK hx h))]
    exact (slope_le hK hx h).trans (mul_le_of_le_one_right h₄ h₃.2)
  intro x hx y hy
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₁ hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₁ hy h

/-- The magnetization is the right derivative of the pressure. -/
theorem hasDerivWithinAt_pressure (hK : Summable K) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (pressure K) (magnetization K x) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((continuousWithinAt_magnetization hK hx).mono Set.Ioi_subset_Ici_self) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.mpr hy
    rw [slope_def_field, le_div_iff₀ hy', mul_comm]
    exact slope_ge hK hx (le_of_lt hy)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.mpr hy
    rw [slope_def_field, div_le_iff₀ hy', mul_comm]
    exact slope_le hK hx (le_of_lt hy)

/-- The sum of the couplings inside an interval of length `N`. -/
theorem pairEnergy_plus (D : ℕ → ℝ≥0) (N : ℕ) :
    pairEnergy D N 0 = ∑ j ∈ range N, ∑ l ∈ range j, (D (l + 1) : ℝ) := by
  induction N with
  | zero => simp [pairEnergy]
  | succ N ih =>
    rw [pairEnergy_first, sum_range_succ, ← ih]
    simp only [Pi.zero_apply, spin_zero, mul_one, one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ (D (l + 1) : ℝ)) N]
    rfl

theorem tendsto_pairs (hD : Summable D) :
    Tendsto (fun N : ℕ ↦ pairEnergy D N 0 / N) atTop (𝓝 (total D)) := by
  refine (StatMech.Excess.summable_shift hD).hasSum.tendsto_sum_nat.cesaro.congr fun N ↦ ?_
  rw [pairEnergy_plus, inv_mul_eq_div]

/-- With plus spins outside the mean of the interaction energy with couplings `D` is at least the
sum of these couplings times the square of the magnetization. -/
theorem mul_sq_le_avg (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) (D : ℕ → ℝ≥0) (N : ℕ) :
    pairEnergy D N 0 * magnetization K h ^ 2 ≤
      avg (full K N (plusField K N h)) (pairEnergy D N) := by
  have hH := full_mem K (plusField_nonneg (N := N) K hh)
  have h₁ (i : Fin N) :
      magnetization K h ≤ avg (full K N (plusField K N h)) fun σ ↦ spin (σ i) :=
    magnetization_le_mean hK hh i
  have h₂ (i l : Fin N) : magnetization K h ^ 2 ≤
      avg (full K N (plusField K N h)) fun σ ↦ spin (σ i) * spin (σ l) := by
    rw [sq]
    exact (mul_le_mul (h₁ i) (h₁ l) (magnetization_mem hK hh).1
      (avg_nonneg hH (mem_spin i))).trans (avg_mul_le hH (mem_spin i) (mem_spin l))
  unfold pairEnergy
  rw [avg_sum, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [avg_sum, sum_mul]
  refine sum_le_sum fun l _ ↦ ?_
  rw [avg_const_mul, Pi.zero_apply, Pi.zero_apply, spin_zero, mul_one, mul_one]
  exact mul_le_mul_of_nonneg_left (h₂ i l) (NNReal.coe_nonneg _)

end Pressure

open Pressure

/-- The pressure in the field `h` is the pressure without field plus the integral of the
magnetization. -/
theorem pressure_sub (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    pressure K h - pressure K 0 = ∫ t in (0)..h, magnetization K t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hh
    ((continuousOn_pressure hK).mono Set.Icc_subset_Ici_self)
    (fun x hx ↦ hasDerivWithinAt_pressure hK hx.1.le) ?_).symm
  refine MonotoneOn.intervalIntegrable ((magnetization_monotoneOn hK).mono ?_)
  rw [Set.uIcc_of_le hh]
  exact Set.Icc_subset_Ici_self

/-- Removing the couplings `D` in the field `h` lowers the pressure by at least `ℓ m²`, with the
total `ℓ` of `D` and the magnetization `m` after the removal. -/
theorem total_mul_sq_le (hK : Summable K) (hD : D ≤ K) {h : ℝ} (hh : 0 ≤ h) :
    total D * magnetization (K - D) h ^ 2 ≤ pressure K h - pressure (K - D) h := by
  have hle : K - D ≤ K := fun _ ↦ tsub_le_self
  have hsub : K - (K - D) = D := funext fun d ↦ tsub_tsub_cancel_of_le (hD d)
  have hH : Summable (K - D) := NNReal.summable_of_le hle hK
  refine le_of_tendsto_of_tendsto' ((tendsto_pairs (NNReal.summable_of_le hD hK)).mul_const _)
    ((tendsto_log_plus hK hh).sub (tendsto_log_plus hH hh)) fun N ↦ ?_
  rw [div_mul_eq_mul_div, ← _root_.sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have h₁ := avg_le_log (full (K - D) N (plusField (K - D) N h)) fun σ ↦ pairEnergy D N σ +
    ∑ i, (plusField K N h i - plusField (K - D) N h i) * spin (σ i)
  have h₂ := full_eq_add hle N h
  rw [hsub] at h₂
  rw [avg_add, ← h₂] at h₁
  have h₃ := avg_nonneg (full_mem (K - D) (plusField_nonneg (N := N) (K - D) hh))
    (field_mem fun i ↦ sub_nonneg.mpr (plusField_mono hK hle N h i))
  have h₄ := mul_sq_le_avg hH hh D N
  rw [partition_eq, partition_eq]
  linarith

end StatMech.IsingChain
