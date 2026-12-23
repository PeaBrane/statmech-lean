module

public import StatMech.Ising.Chain.Volume
public import StatMech.Ising.Chain.JoiningContraction
public import StatMech.RandomCurrent.HighTemp

/-!
# No order for small couplings

The mean of a spin is at most the sum over all other points of the hyperbolic tangent of the
coupling times the mean at that point. In the limit of long intervals the magnetization `m`
satisfies `m ≤ 4 S m`, where `S` is the total coupling to one side. So it vanishes for `4 S < 1`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Filter Topology Finset
open StatMech.RandomCurrent
open StatMech.IsingChain.VolumeEnergy StatMech.IsingChain.Volume
namespace StatMech.IsingChain

variable {K : ℕ → ℝ≥0}

namespace JoiningSmall

theorem tanh_le_two_mul {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ 2 * t := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp t * Real.exp (-(2 * t)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 := Real.add_one_le_exp (-(2 * t))
  have h3 := Real.exp_pos t
  have h4 := Real.exp_pos (-t)
  nlinarith [mul_nonneg ht h4.le]

theorem tanh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le

/-- The middle spin of `2 n + 1` points. -/
def middle (K : ℕ → ℝ≥0) (n : ℕ) : ℝ := site K 0 (2 * n + 1) n

theorem middle_nonneg (K : ℕ → ℝ≥0) (n : ℕ) : 0 ≤ middle K n := site_nonneg K le_rfl _ _

/-- The bound for the mean at distance `d + 1` from the middle of `2 n + 1` points. -/
def bound (K : ℕ → ℝ≥0) (n d : ℕ) : ℝ := if d < n then middle K (n - 1 - d) else 1

/-- The mean of the middle spin is at most a sum over the other spins and the field. -/
theorem middle_le_sum (K : ℕ → ℝ≥0) (n : ℕ) :
    middle K n ≤ 2 * (∑ y ∈ range (2 * n + 1), (if n < y then (K (y - n) : ℝ) *
        site K 0 (2 * n + 1) y else 0) +
      ∑ x ∈ range (2 * n + 1), (if x < n then (K (n - x) : ℝ) * site K 0 (2 * n + 1) x else 0) +
      plusField K (2 * n + 1) 0 ⟨n, by omega⟩) := by
  set N := 2 * n + 1 with hN
  set i : Fin N := ⟨n, by omega⟩ with hi
  set G := ghostNetwork (line N)
  set J := ghostCoupling (coupling K N) (plusField K N 0) with hJdef
  have hJ : ∀ e, 0 ≤ J e := fun e ↦ by
    cases e with
    | inl e => exact coupling_nonneg K N e
    | inr x => exact plusField_nonneg K le_rfl x
  have hcorr (y : Fin N) : corr G J (pair (some y) none) = site K 0 N y := by
    rw [← mean_eq_corr, site_eq]
  have hstep := corr_first_step_le G hJ (x := some i) (δ := none) (by simp)
  rw [hcorr i] at hstep
  refine hstep.trans ?_
  have h1 : ∑ e ∈ incident G (some i), Real.tanh (J e) * corr G J (pair (other G (some i) e) none) ≤
      ∑ e, if e ∈ incident G (some i) then
        2 * J e * corr G J (pair (other G (some i) e) none) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_right (tanh_le_two_mul (hJ e)) (corr_nonneg G hJ _)
  refine h1.trans ?_
  rw [Fintype.sum_sum_type, mul_add, Fintype.sum_prod_type]
  refine add_le_add ?_ ?_
  · -- The pairs that contain the middle point.
    have h2 (x y : Fin N) : (if (Sum.inl (x, y) : _ ⊕ Fin N) ∈ incident G (some i) then
        2 * J (Sum.inl (x, y)) * corr G J (pair (other G (some i) (Sum.inl (x, y))) none)
          else 0) =
        (if x = i then 2 * (if i < y then (K (y - n) : ℝ) * site K 0 N y else 0) else 0) +
          if y = i then 2 * (if x < i then (K (n - x) : ℝ) * site K 0 N x else 0) else 0 := by
      have hs : G.src (Sum.inl (x, y)) = some x := rfl
      have hd : G.dst (Sum.inl (x, y)) = some y := rfl
      have hc : J (Sum.inl (x, y)) = if x < y then (K (y - x) : ℝ) else 0 := rfl
      by_cases hx : x = i
      · subst hx
        have ho : other G (some i) (Sum.inl (i, y)) = some y := by simp [other, hs, hd]
        rw [ite_eq_left ((mem_incident G).mpr (.inl hs)), ho, hcorr, hc, ite_eq_left rfl]
        by_cases hy : y = i
        · subst hy
          simp
        · rw [ite_eq_right hy, add_zero, show (i : ℕ) = n from rfl]
          split_ifs <;> ring
      · have ho : other G (some i) (Sum.inl (x, y)) = some x := by simp [other, hs, hx]
        rw [ite_eq_right hx, zero_add]
        by_cases hy : y = i
        · subst hy
          rw [ite_eq_left ((mem_incident G).mpr (.inr hd)), ho, hcorr, hc, ite_eq_left rfl]
          split_ifs <;> ring
        · rw [ite_eq_right hy, ite_eq_right]
          rw [mem_incident, hs, hd]
          simp [hx, hy]
    refine le_of_eq ?_
    simp only [h2, sum_add_distrib]
    rw [sum_comm (f := fun x y ↦ if x = i then _ else _)]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [← mul_sum, ← mul_sum, ← mul_add, ← Fin.sum_univ_eq_sum_range (fun y ↦ if n < y then
      (K (y - n) : ℝ) * site K 0 N y else 0), ← Fin.sum_univ_eq_sum_range (fun x ↦ if x < n then
      (K (n - x) : ℝ) * site K 0 N x else 0)]
    rfl
  · -- The field.
    rw [sum_eq_single i]
    · split_ifs
      · refine mul_le_of_le_one_right ?_ (corr_le_one G hJ _)
        exact mul_nonneg zero_le_two (hJ _)
      · exact mul_nonneg zero_le_two (plusField_nonneg K le_rfl _)
    · intro x _ hx
      rw [ite_eq_right]
      rw [mem_incident]
      change ¬ (some x = some i ∨ none = some i)
      simp [hx]
    · exact fun h ↦ absurd (mem_univ i) h

theorem middle_le_tsum (hK : Summable K) (n : ℕ) :
    middle K n ≤ ∑' d : ℕ, 4 * (K (d + 1) : ℝ) * bound K n d := by
  have hs (a : ℕ) : Summable fun k : ℕ ↦ (K (a + k) : ℝ) := VolumeEnergy.summable_shift hK a
  have hs1 : Summable fun d : ℕ ↦ (K (d + 1) : ℝ) := (hs 1).congr fun d ↦ by rw [add_comm]
  have hle (d : ℕ) : bound K n d ≤ 1 := by
    unfold bound
    split_ifs
    exacts [site_le_one K 0 _ _, le_rfl]
  have h0 (d : ℕ) : 0 ≤ bound K n d := by
    unfold bound
    split_ifs
    exacts [middle_nonneg K _, zero_le_one]
  have hsum : Summable fun d : ℕ ↦ 4 * (K (d + 1) : ℝ) * bound K n d :=
    (hs1.mul_left 4).of_nonneg_of_le (fun d ↦ by have := h0 d; positivity) fun d ↦
      mul_le_of_le_one_right (by positivity) (hle d)
  refine (middle_le_sum K n).trans ?_
  rw [← hsum.sum_add_tsum_nat_add n]
  have h1 : ∑ y ∈ range (2 * n + 1), (if n < y then (K (y - n) : ℝ) *
      site K 0 (2 * n + 1) y else 0) ≤ ∑ d ∈ range n, (K (d + 1) : ℝ) * bound K n d := by
    rw [show 2 * n + 1 = (n + 1) + n by ring, sum_range_add, sum_eq_zero fun y hy ↦
      ite_eq_right (by have := mem_range.mp hy; omega), zero_add]
    refine sum_le_sum fun d hd ↦ ?_
    have hd := mem_range.mp hd
    rw [ite_eq_left (by omega), show n + 1 + d - n = d + 1 by omega, bound, ite_eq_left hd]
    exact mul_le_mul_of_nonneg_left (site_anti hK le_rfl (by omega) (by omega) (by omega))
      (NNReal.coe_nonneg _)
  have h2 : ∑ x ∈ range (2 * n + 1), (if x < n then (K (n - x) : ℝ) *
      site K 0 (2 * n + 1) x else 0) ≤ ∑ d ∈ range n, (K (d + 1) : ℝ) * bound K n d := by
    rw [show range (2 * n + 1) = range (n + (n + 1)) by congr 1; ring, sum_range_add,
      sum_eq_zero (s := range (n + 1)) fun x _ ↦ ite_eq_right (by omega), add_zero,
      ← sum_range_reflect]
    refine sum_le_sum fun d hd ↦ ?_
    have hd := mem_range.mp hd
    rw [ite_eq_left (by omega), show n - (n - 1 - d) = d + 1 by omega, bound, ite_eq_left hd]
    exact mul_le_mul_of_nonneg_left (site_anti hK le_rfl (by omega) (by omega) (by omega))
      (NNReal.coe_nonneg _)
  have h3 : plusField K (2 * n + 1) 0 ⟨n, by omega⟩ = 2 * ∑' k : ℕ, (K (k + n + 1) : ℝ) := by
    rw [plusField, zero_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (two_mul _).symm
    · exact tsum_congr fun k ↦ by congr 2; simp only; omega
    · exact tsum_congr fun k ↦ by congr 2; simp only; omega
  have h4 : ∑' k : ℕ, 4 * (K (k + n + 1) : ℝ) * bound K n (k + n) =
      4 * ∑' k : ℕ, (K (k + n + 1) : ℝ) := by
    rw [← _root_.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [bound, ite_eq_right (by omega), mul_one]
  have h5 : ∑ d ∈ range n, 4 * (K (d + 1) : ℝ) * bound K n d =
      4 * ∑ d ∈ range n, (K (d + 1) : ℝ) * bound K n d := by
    rw [mul_sum]
    exact sum_congr rfl fun d _ ↦ mul_assoc _ _ _
  rw [h3, h4, h5]
  linarith

end JoiningSmall

open JoiningSmall

/-- The magnetization vanishes if four times the total coupling to one side is less than `1`. -/
theorem magnetization_eq_zero (hK : Summable K) (h : 4 * ∑' d : ℕ, (K (d + 1) : ℝ) < 1) :
    magnetization K 0 = 0 := by
  have hs1 : Summable fun d : ℕ ↦ (K (d + 1) : ℝ) :=
    (VolumeEnergy.summable_shift hK 1).congr fun d ↦ by rw [add_comm]
  have hlim : Tendsto (middle K) atTop (𝓝 (magnetization K 0)) :=
    (tendsto_magnetization hK le_rfl).congr fun n ↦ middle_eq K 0 n
  have hbound (d : ℕ) : Tendsto (fun n ↦ bound K n d) atTop (𝓝 (magnetization K 0)) := by
    have h1 : Tendsto (fun n ↦ n - 1 - d) atTop atTop :=
      (tendsto_sub_atTop_nat d).comp (tendsto_sub_atTop_nat 1)
    refine (hlim.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    simp [bound, hn]
  have hsum : Tendsto (fun n ↦ ∑' d : ℕ, 4 * (K (d + 1) : ℝ) * bound K n d) atTop
      (𝓝 (∑' d : ℕ, 4 * (K (d + 1) : ℝ) * magnetization K 0)) := by
    refine tendsto_tsum_of_dominated_convergence (hs1.mul_left 4)
      (fun d ↦ (hbound d).const_mul _) (.of_forall fun n d ↦ ?_)
    have h1 : 0 ≤ bound K n d ∧ bound K n d ≤ 1 := by
      unfold bound
      split_ifs
      exacts [⟨middle_nonneg K _, site_le_one K 0 _ _⟩, ⟨zero_le_one, le_rfl⟩]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h1.1)]
    exact mul_le_of_le_one_right (by positivity) h1.2
  have hle := le_of_tendsto_of_tendsto' hlim hsum fun n ↦ middle_le_tsum hK n
  rw [_root_.tsum_mul_right, _root_.tsum_mul_left] at hle
  have h0 := (magnetization_mem hK le_rfl).1
  nlinarith

end StatMech.IsingChain
