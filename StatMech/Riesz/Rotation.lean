module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import StatMech.Riesz.Chamber

@[expose] public section

/-!
# Re-rooting symmetry

Re-rooting at the next particle, `Y'_j = Y_{j+1} - Y_1`, is an affine map of order `N` that rotates
the cyclic gaps, preserves the chamber and the Palm energy, and preserves Lebesgue measure (its
linear part has `|det| = 1` because its `N`-th power is the identity). Hence every cyclic gap has mean
one under the Palm law, and `E Y_i = i`.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set

variable {N : ℕ}

/-! ### Gaps -/

/-- The cyclic gap `D_k = Y_{k+1} - Y_k`. -/
def gap (N : ℕ) (y : Config N) (k : ℕ) : ℝ := pos N y (k + 1) - pos N y k

theorem sum_gap (hN : 1 ≤ N) (y : Config N) : ∑ k ∈ Finset.range N, gap N y k = N := by
  simp only [gap]
  rw [Finset.sum_range_sub (fun k ↦ pos N y k), pos_self hN, pos_zero, sub_zero]

theorem pos_eq_sum_gap (y : Config N) (i : ℕ) : pos N y i = ∑ k ∈ Finset.range i, gap N y k := by
  simp only [gap]
  rw [Finset.sum_range_sub (fun k ↦ pos N y k), pos_zero, sub_zero]

theorem mem_chamber_iff_gap {y : Config N} : y ∈ chamber N ↔ ∀ k < N, 0 < gap N y k := by
  simp only [mem_chamber, gap, sub_pos]

theorem continuous_gap (k : ℕ) : Continuous fun y : Config N ↦ gap N y k :=
  (continuous_pos (k + 1)).sub (continuous_pos k)

/-! ### The re-rooting map -/

/-- Linear part of re-rooting. -/
def rotLin (N : ℕ) : Config N →L[ℝ] Config N :=
  (EuclideanSpace.equiv (Fin (N - 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin (N - 1) ↦ posL N (k + 2) - posL N 1)

/-- Constant part of re-rooting. -/
def rotConst (N : ℕ) : Config N :=
  WithLp.toLp 2 fun k : Fin (N - 1) ↦ posC N (k + 2) - posC N 1

/-- Re-rooting at the next particle: `Y'_j = Y_{j+1} - Y_1`. -/
def rot (N : ℕ) (y : Config N) : Config N := rotLin N y + rotConst N

theorem rot_apply (y : Config N) (k : Fin (N - 1)) :
    rot N y k = pos N y (k + 2) - pos N y 1 := by
  simp [rot, rotLin, rotConst, pos_eq]
  ring

theorem continuous_rot : Continuous (rot N) := (rotLin N).continuous.add continuous_const

theorem measurable_rot : Measurable (rot N) := continuous_rot.measurable

theorem pos_rot {y : Config N} {j : ℕ} (hj : j ≤ N - 1) :
    pos N (rot N y) j = pos N y (j + 1) - pos N y 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [pos_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < N - 1 := by omega
    rw [show k + 1 = ((⟨k, hk⟩ : Fin (N - 1)) : ℕ) + 1 from rfl, pos_succ_coord, rot_apply]

theorem gap_rot (hN : 2 ≤ N) (y : Config N) {k : ℕ} (hk : k < N) :
    gap N (rot N y) k = gap N y ((k + 1) % N) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk' | hk'
  · rw [Nat.mod_eq_of_lt hk', gap, gap, pos_rot (by omega), pos_rot (by omega)]
    ring
  · have hk'' : k + 1 = N := hk'
    rw [hk'', Nat.mod_self, gap, gap, hk'', pos_self (by omega),
      pos_rot (show k ≤ N - 1 by omega), hk'', pos_self (by omega), zero_add, pos_zero]
    ring

theorem rot_mem_chamber_iff (hN : 2 ≤ N) {y : Config N} :
    rot N y ∈ chamber N ↔ y ∈ chamber N := by
  simp only [mem_chamber_iff_gap]
  constructor
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have := h (N - 1) (by omega)
      rwa [gap_rot hN y (by omega), Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self] at this
    · have := h (k - 1) (by omega)
      rwa [gap_rot hN y (by omega), Nat.sub_add_cancel hk0, Nat.mod_eq_of_lt hk] at this
  · intro h k hk
    rw [gap_rot hN y hk]
    exact h _ (Nat.mod_lt _ (by omega))

/-! ### Invariance of the energy -/

private theorem sum_pairs_first (F : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range j, F i j =
      ∑ j ∈ Finset.range m, (F 0 (j + 1) + ∑ i ∈ Finset.range j, F (i + 1) (j + 1)) := by
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_range_succ', add_comm]

private theorem sum_pairs_last (F : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range j, F i j =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, F i j + ∑ i ∈ Finset.range m, F i m :=
  Finset.sum_range_succ _ _

variable {a : ℝ}

theorem energy_rot (ha0 : 0 ≤ a) (ha1 : a < 1) (hN : 2 ≤ N) {y : Config N}
    (hy : y ∈ chamber N) : energy a N (rot N y) = energy a N y := by
  have hL : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : Finset.range N = Finset.range (N - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
  unfold energy
  rw [hr]
  conv_lhs => rw [sum_pairs_last]
  conv_rhs => rw [sum_pairs_first, Finset.sum_add_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hi' := Finset.mem_range.1 hi
    rw [pos_rot (by omega), pos_rot (by omega)]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [pos_rot le_rfl, pos_rot (by omega), Nat.sub_add_cancel (by omega : 1 ≤ N),
      pos_self (by omega), pos_zero, sub_zero]
    have hs := sep_mem (by omega) hy (Nat.zero_lt_succ i) (by omega : i + 1 < N)
    rw [pos_zero, sub_zero] at hs
    rw [show (N : ℝ) - pos N y 1 - (pos N y (i + 1) - pos N y 1) = N - pos N y (i + 1) by ring]
    exact kernel_reflect ha0 ha1 hL hs.1.le hs.2.le

/-! ### Measure preservation -/

theorem gap_rot_iterate (hN : 2 ≤ N) (y : Config N) (n : ℕ) {k : ℕ} (hk : k < N) :
    gap N ((rot N)^[n] y) k = gap N y ((k + n) % N) := by
  induction n generalizing k with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ n ih =>
    rw [Function.iterate_succ_apply', gap_rot hN _ hk, ih (Nat.mod_lt _ (by omega))]
    congr 1
    rw [Nat.mod_add_mod]
    ring_nf

theorem rot_iterate_self (hN : 2 ≤ N) (y : Config N) : (rot N)^[N] y = y := by
  refine PiLp.ext fun k ↦ ?_
  have h1 := pos_succ_coord ((rot N)^[N] y) k
  have h2 := pos_succ_coord y k
  simp only at h1 h2
  rw [← h1, ← h2, pos_eq_sum_gap, pos_eq_sum_gap]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < N := by have := Finset.mem_range.1 hl; omega
  rw [gap_rot_iterate hN y N hl', Nat.add_mod_right, Nat.mod_eq_of_lt hl']

theorem rot_iterate_eq (y : Config N) (n : ℕ) :
    (rot N)^[n] y = ((rotLin N : Module.End ℝ (Config N)) ^ n) y + (rot N)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pow_succ',
      mul_apply_eq_comp]
    simp only [rot, map_add, ContinuousLinearMap.coe_coe]
    abel

theorem rotLin_pow_self (hN : 2 ≤ N) : ((rotLin N : Module.End ℝ (Config N)) ^ N) = 1 := by
  refine LinearMap.ext fun y ↦ ?_
  have h := rot_iterate_eq y N
  rw [rot_iterate_self hN, rot_iterate_self hN, add_zero] at h
  rw [one_apply_eq_self]
  exact h.symm

theorem abs_det_rotLin (hN : 2 ≤ N) : |LinearMap.det (rotLin N : Config N →ₗ[ℝ] Config N)| = 1 := by
  have h := congrArg LinearMap.det (rotLin_pow_self hN)
  rw [map_pow, map_one] at h
  have h' : |LinearMap.det (rotLin N : Config N →ₗ[ℝ] Config N)| ^ N = 1 := by
    rw [← abs_pow, h, abs_one]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).1 h'

theorem measurePreserving_rot (hN : 2 ≤ N) : MeasurePreserving (rot N) volume volume := by
  have hdet := abs_det_rotLin hN
  have hne : LinearMap.det (rotLin N : Config N →ₗ[ℝ] Config N) ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; exact zero_ne_one hdet
  have hlin : MeasurePreserving (rotLin N) volume volume := by
    refine ⟨(rotLin N).continuous.measurable, ?_⟩
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Config N)) hne
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  exact (measurePreserving_add_right volume (rotConst N)).comp hlin

/-! ### Invariance of the Palm law and mean gaps -/

variable {β : ℝ}

/-- The unnormalized Palm density `1_C exp(-β H)`. -/
private def weightDensity (a β : ℝ) (N : ℕ) : Config N → ENNReal :=
  (chamber N).indicator fun y ↦ ENNReal.ofReal (boltzmann a β N y)

private theorem measurable_weightDensity (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 1 ≤ N) :
    Measurable (weightDensity a β N) := by
  classical
  rw [weightDensity, ← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_chamber
  exact ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_energy ha0 ha1 hN).const_smul β |>.neg.rexp)

private theorem weightDensity_rot (ha0 : 0 ≤ a) (ha1 : a < 1) (hN : 2 ≤ N) (y : Config N) :
    weightDensity a β N (rot N y) = weightDensity a β N y := by
  by_cases hy : y ∈ chamber N
  · rw [weightDensity, Set.indicator_of_mem ((rot_mem_chamber_iff hN).2 hy),
      Set.indicator_of_mem hy, boltzmann, boltzmann, energy_rot ha0 ha1 hN hy]
  · rw [weightDensity, Set.indicator_of_notMem (mt (rot_mem_chamber_iff hN).1 hy),
      Set.indicator_of_notMem hy]

theorem map_rot_palmLaw (ha0 : 0 ≤ a) (ha1 : a < 1) (hN : 2 ≤ N) :
    Measure.map (rot N) (palmLaw a β N) = palmLaw a β N := by
  have hw : palmWeight a β N = volume.withDensity (weightDensity a β N) := by
    rw [palmWeight_eq, weightDensity, withDensity_indicator measurableSet_chamber]
  have hmap : Measure.map (rot N) (palmWeight a β N) = palmWeight a β N := by
    ext A hA
    rw [Measure.map_apply measurable_rot hA, hw, withDensity_apply _ (measurable_rot hA),
      withDensity_apply _ hA, ← lintegral_indicator (measurable_rot hA), ← lintegral_indicator hA]
    have hcomp : ((rot N) ⁻¹' A).indicator (weightDensity a β N) =
        fun y ↦ A.indicator (weightDensity a β N) (rot N y) := by
      funext y
      by_cases h : rot N y ∈ A
      · rw [Set.indicator_of_mem (show y ∈ rot N ⁻¹' A from h), Set.indicator_of_mem h,
          weightDensity_rot ha0 ha1 hN]
      · rw [Set.indicator_of_notMem (show y ∉ rot N ⁻¹' A from h), Set.indicator_of_notMem h]
    rw [hcomp, (measurePreserving_rot hN).lintegral_comp
      ((measurable_weightDensity ha0 ha1.le (by omega)).indicator hA)]
  rw [palmLaw, Measure.map_smul _ measurable_rot.aemeasurable, hmap]

theorem integral_comp_rot (ha0 : 0 ≤ a) (ha1 : a < 1) (hN : 2 ≤ N) {f : Config N → ℝ}
    (hf : Continuous f) : ∫ y, f (rot N y) ∂palmLaw a β N = ∫ y, f y ∂palmLaw a β N := by
  rw [← integral_map measurable_rot.aemeasurable hf.aestronglyMeasurable,
    map_rot_palmLaw ha0 ha1 hN]

theorem integrable_gap (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) {k : ℕ}
    (hk : k < N) : Integrable (fun y ↦ gap N y k) (palmLaw a β N) := by
  have := isProbabilityMeasure_palmLaw ha0 ha1 hβ hN
  refine Integrable.of_bound (continuous_gap k).aestronglyMeasurable N ?_
  filter_upwards [ae_palmLaw_chamber a β N] with y hy
  have h1 := pos_lt_pos hy (Nat.lt_succ_self k) hk
  have h2 := pos_le hN hy (i := k + 1) hk
  have h3 := pos_nonneg hy hk.le
  rw [Real.norm_eq_abs, abs_le, gap]
  constructor <;> linarith

theorem integral_gap (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 ≤ β) (hN : 2 ≤ N) {k : ℕ}
    (hk : k < N) : ∫ y, gap N y k ∂palmLaw a β N = 1 := by
  have hP := isProbabilityMeasure_palmLaw ha0 ha1.le hβ (by omega : 1 ≤ N)
  have hstep : ∀ k, k + 1 < N →
      ∫ y, gap N y (k + 1) ∂palmLaw a β N = ∫ y, gap N y k ∂palmLaw a β N := by
    intro k hk
    rw [← integral_comp_rot ha0 ha1 hN (f := fun y ↦ gap N y k) (continuous_gap k)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [gap_rot hN y (by omega), Nat.mod_eq_of_lt hk]
  have hall : ∀ k < N, ∫ y, gap N y k ∂palmLaw a β N = ∫ y, gap N y 0 ∂palmLaw a β N := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k hk, ih (by omega)]
  have hsum : ∑ k ∈ Finset.range N, ∫ y, gap N y k ∂palmLaw a β N = N := by
    rw [← integral_finsetSum _ fun k hk ↦
      integrable_gap ha0 ha1.le hβ (by omega) (Finset.mem_range.1 hk)]
    simp_rw [sum_gap (by omega : 1 ≤ N)]
    simp
  rw [Finset.sum_congr rfl fun k hk ↦ hall k (Finset.mem_range.1 hk), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [hall k hk]
  exact mul_left_cancel₀ hN0 (hsum.trans (mul_one (N : ℝ)).symm)

theorem integral_pos (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 ≤ β) (hN : 2 ≤ N) {i : ℕ}
    (hi : i ≤ N) : ∫ y, pos N y i ∂palmLaw a β N = i := by
  simp_rw [pos_eq_sum_gap]
  rw [integral_finsetSum _ fun k hk ↦ integrable_gap ha0 ha1.le hβ (by omega)
    (lt_of_lt_of_le (Finset.mem_range.1 hk) hi)]
  rw [Finset.sum_congr rfl fun k hk ↦ integral_gap ha0 ha1 hβ hN
    (lt_of_lt_of_le (Finset.mem_range.1 hk) hi)]
  simp

end

end Peapods.NegativeRiesz
