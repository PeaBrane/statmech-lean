module

public import StatMech.Ising.Chain.Volume
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The pressure and the deficit

In a field `h ≥ 0` the increments `log Z (N + 1) - log Z N` are nondecreasing and bounded. So the
pressure exists, and the deficit is nondecreasing. Cutting a long interval into blocks bounds the
deficit by the couplings between neighboring blocks. The boundary condition does not change the
pressure.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin spin_add spin_zero)
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.IsingChain.VolumeGriffiths StatMech.IsingChain.VolumeEnergy
namespace StatMech.IsingChain

variable {K : ℕ → ℝ≥0}

namespace PressureLimit

theorem spin_mul_spin_le (u v : Bit) : spin u * spin v ≤ 1 := by
  rw [← spin_add]
  exact spin_le_one _

/-- The logarithm of the partition sum with free boundary conditions. -/
def logZ (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) : ℝ := Real.log (partition K N fun _ ↦ h)

theorem logZ_zero (K : ℕ → ℝ≥0) (h : ℝ) : logZ K h 0 = 0 := by
  simp [logZ, partition, weight, pairEnergy]

theorem full_const_first (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) (σ : Fin (N + 1) → Bit) :
    full K (N + 1) (fun _ ↦ h) σ = full K N (fun _ ↦ h) (Fin.tail σ) +
      (h * spin (σ 0) + ∑ l : Fin N, (K (l + 1) : ℝ) * (spin (σ 0) * spin (σ l.succ))) := by
  simp only [full, pairEnergy_first, Fin.sum_univ_succ, Fin.tail, mul_sum, mul_left_comm (spin _)]
  ring

theorem full_const_last (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) (σ : Fin (N + 1) → Bit) :
    full K (N + 1) (fun _ ↦ h) σ = full K N (fun _ ↦ h) (Fin.init σ) +
      (h * spin (σ (Fin.last N)) +
        ∑ l : Fin N, (K (N - l) : ℝ) * (spin (σ (Fin.last N)) * spin (σ l.castSucc))) := by
  simp only [full, pairEnergy_last, Fin.sum_univ_castSucc, Fin.init, mul_sum,
    mul_left_comm (spin _)]
  ring

theorem part_tail {N : ℕ} (H : (Fin N → Bit) → ℝ) :
    (part fun σ : Fin (N + 1) → Bit ↦ H (Fin.tail σ)) = 2 * part H := by
  simp only [part, sum_first, Fin.tail_cons, mul_sum, two_mul]

theorem part_init {N : ℕ} (H : (Fin N → Bit) → ℝ) :
    (part fun σ : Fin (N + 1) → Bit ↦ H (Fin.init σ)) = 2 * part H := by
  simp only [part, sum_last, Fin.init_snoc, mul_sum, two_mul]

/-- The partition sums are logarithmically convex in the length of the interval. -/
theorem partition_sq_le (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    partition K (N + 1) (fun _ ↦ h) ^ 2 ≤
      partition K N (fun _ ↦ h) * partition K (N + 2) fun _ ↦ h := by
  let H : (Fin (N + 2) → Bit) → ℝ := fun σ ↦ full K N (fun _ ↦ h) (Fin.tail (Fin.init σ))
  let A : (Fin (N + 2) → Bit) → ℝ := fun σ ↦ h * spin (σ 0) +
    ∑ l : Fin N, (K (l + 1) : ℝ) * (spin (σ 0) * spin (σ l.succ.castSucc))
  let B : (Fin (N + 2) → Bit) → ℝ := fun σ ↦ h * spin (σ (Fin.last (N + 1))) +
    ∑ l : Fin N, (K (N - l) : ℝ) * (spin (σ (Fin.last (N + 1))) * spin (σ l.succ.castSucc))
  let C : (Fin (N + 2) → Bit) → ℝ := fun σ ↦
    (K (N + 1) : ℝ) * (spin (σ (Fin.last (N + 1))) * spin (σ 0))
  have hA : A ∈ Positive (Fin (N + 2)) := mem_add (mem_const_mul hh (mem_spin _))
    (mem_sum _ fun l _ ↦ mem_const_mul (NNReal.coe_nonneg _) (mem_mul (mem_spin _) (mem_spin _)))
  have hB : B ∈ Positive (Fin (N + 2)) := mem_add (mem_const_mul hh (mem_spin _))
    (mem_sum _ fun l _ ↦ mem_const_mul (NNReal.coe_nonneg _) (mem_mul (mem_spin _) (mem_spin _)))
  have hC : C ∈ Positive (Fin (N + 2)) :=
    mem_const_mul (NNReal.coe_nonneg _) (mem_mul (mem_spin _) (mem_spin _))
  have hH : H ∈ Positive (Fin (N + 2)) := by
    refine mem_add (mem_sum _ fun i _ ↦ mem_sum _ fun l _ ↦ mem_const_mul (NNReal.coe_nonneg _)
      (mem_mul (mem_spin i.succ.castSucc) (mem_spin l.succ.castSucc)))
      (mem_sum _ fun i _ ↦ mem_const_mul hh (mem_spin i.succ.castSucc))
  have h₁ : part (fun σ ↦ H σ + A σ) = 2 * partition K (N + 1) fun _ ↦ h := by
    rw [partition_eq, ← part_init]
    congr 1
    funext σ
    rw [full_const_first]
    rfl
  have h₂ : part (fun σ ↦ H σ + B σ) = 2 * partition K (N + 1) fun _ ↦ h := by
    rw [partition_eq, ← part_tail]
    congr 1
    funext σ
    rw [full_const_last, ← Fin.tail_init_eq_init_tail]
    rfl
  have h₃ : part H = 4 * partition K N fun _ ↦ h := by
    rw [show part H = part fun σ : Fin (N + 2) → Bit ↦
      (fun τ : Fin (N + 1) → Bit ↦ full K N (fun _ ↦ h) (Fin.tail τ)) (Fin.init σ) from rfl,
      part_init fun τ ↦ full K N (fun _ ↦ h) (Fin.tail τ), part_tail (full K N fun _ ↦ h),
      partition_eq]
    ring
  have h₄ : partition K (N + 2) (fun _ ↦ h) = part fun σ ↦ H σ + (A σ + B σ) + C σ := by
    rw [partition_eq]
    congr 1
    funext σ
    rw [full_const_last, full_const_first, Fin.sum_univ_succ]
    simp only [H, A, B, C, Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right,
      Fin.castSucc_zero, Fin.init]
    ring
  have h₅ := part_mul_part_le hH hA hB
  have h₆ : part (fun σ ↦ H σ + (A σ + B σ)) ≤ part fun σ ↦ H σ + (A σ + B σ) + C σ := by
    have h₇ := (avg_nonneg (mem_add hH (mem_add hA hB)) hC).trans (avg_le_log _ _)
    exact (Real.log_le_log_iff (part_pos _) (part_pos _)).mp (sub_nonneg.mp h₇)
  have h₈ := mul_le_mul_of_nonneg_left h₆ (part_pos H).le
  rw [h₁, h₂] at h₅
  rw [h₃, ← h₄] at h₈
  rw [h₃] at h₅
  nlinarith

/-- The increments of `log Z`. -/
def increment (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) : ℝ := logZ K h (N + 1) - logZ K h N

theorem increment_mono (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) : Monotone (increment K h) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have h₀ (M : ℕ) : 0 < partition K M fun _ ↦ h := partition_pos _ _ _
  have h₁ := Real.log_le_log (pow_pos (h₀ _) 2) (partition_sq_le K hh N)
  rw [Real.log_pow, Real.log_mul (h₀ _).ne' (h₀ _).ne'] at h₁
  simp only [increment, logZ]
  push_cast at h₁
  linarith

theorem sum_le_total (hK : Summable K) (N : ℕ) : ∑ l : Fin N, (K (l + 1) : ℝ) ≤ total K := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (K (l + 1) : ℝ)) N]
  exact (StatMech.Excess.summable_shift hK).sum_le_tsum _ fun _ _ ↦ NNReal.coe_nonneg _

theorem increment_le (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    increment K h N ≤ h + total K + Real.log 2 := by
  have h₁ (σ : Fin (N + 1) → Bit) : full K (N + 1) (fun _ ↦ h) σ ≤
      (fun τ ↦ full K N (fun _ ↦ h) τ + (h + total K)) (Fin.tail σ) := by
    rw [full_const_first]
    refine add_le_add le_rfl (add_le_add (mul_le_of_le_one_right hh (spin_le_one _))
      ((sum_le_sum fun l _ ↦ ?_).trans (sum_le_total hK N)))
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (spin_mul_spin_le _ _)
  have h₂ := log_part_mono h₁
  rw [part_tail fun τ ↦ full K N (fun _ ↦ h) τ + (h + total K)] at h₂
  have h₃ : part (fun τ ↦ full K N (fun _ ↦ h) τ + (h + total K)) =
      partition K N (fun _ ↦ h) * Real.exp (h + total K) := by
    rw [partition_eq, part, part, sum_mul]
    exact sum_congr rfl fun _ _ ↦ Real.exp_add _ _
  have h₄ := partition_pos K N fun _ ↦ h
  rw [h₃, Real.log_mul two_ne_zero (by positivity), Real.log_mul h₄.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h₂
  simp only [increment, logZ, partition_eq] at h₂ ⊢
  linarith

theorem sum_increment (K : ℕ → ℝ≥0) (h : ℝ) (N : ℕ) :
    ∑ i ∈ range N, increment K h i = logZ K h N := by
  simp only [increment, sum_range_sub, logZ_zero, sub_zero]

theorem tendsto_logZ (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (increment K h) atTop (𝓝 (pressure K h)) ∧
      Tendsto (fun N : ℕ ↦ logZ K h N / N) atTop (𝓝 (pressure K h)) := by
  have h₁ := tendsto_atTop_ciSup (increment_mono K hh)
    ⟨h + total K + Real.log 2, by rintro _ ⟨N, rfl⟩; exact increment_le hK hh N⟩
  have h₂ : Tendsto (fun N : ℕ ↦ logZ K h N / N) atTop (𝓝 (⨆ N, increment K h N)) :=
    h₁.cesaro.congr fun N ↦ by rw [sum_increment, inv_mul_eq_div]
  have h₃ : pressure K h = ⨆ N, increment K h N := h₂.limUnder_eq
  rw [h₃]
  exact ⟨h₁, h₂⟩

/-- The sum of the couplings of a spin to the spins at distance more than `j` on one side. -/
def outer (K : ℕ → ℝ≥0) (j : ℕ) : ℝ := ∑' k : ℕ, (K (j + 1 + k) : ℝ)

theorem outer_nonneg (K : ℕ → ℝ≥0) (j : ℕ) : 0 ≤ outer K j :=
  tsum_nonneg fun _ ↦ NNReal.coe_nonneg _

theorem tendsto_outer (K : ℕ → ℝ≥0) : Tendsto (outer K) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add fun d ↦ (K (d + 1) : ℝ)).congr fun j ↦ ?_
  exact tsum_congr fun k ↦ by rw [show k + j + 1 = j + 1 + k by omega]

theorem crossing_succ (hK : Summable K) (N : ℕ) :
    crossing K (N + 1) = crossing K N + outer K N := by
  have h₁ : Summable fun d : ℕ ↦ if N ≤ d then (K (d + 1) : ℝ) else 0 :=
    (StatMech.Excess.summable_shift hK).of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp)
      fun _ ↦ by split_ifs <;> simp
  have h₂ : ∑' d : ℕ, (if N ≤ d then (K (d + 1) : ℝ) else 0) = outer K N := by
    rw [← h₁.sum_add_tsum_nat_add N, sum_eq_zero, zero_add]
    · refine tsum_congr fun k ↦ ?_
      rw [ite_eq_left (Nat.le_add_left N k), show k + N + 1 = N + 1 + k by omega]
    · exact fun d hd ↦ ite_eq_right (not_le.mpr (mem_range.mp hd))
  rw [crossing, crossing, ← h₂, ← (StatMech.Excess.summable_min hK N).tsum_add h₁]
  refine tsum_congr fun d ↦ ?_
  split_ifs with h
  · rw [min_eq_right (by omega : N + 1 ≤ d + 1), min_eq_right (by omega : N ≤ d + 1)]
    push_cast
    ring
  · rw [min_eq_left (by omega : d + 1 ≤ N + 1), min_eq_left (by omega : d + 1 ≤ N), add_zero]

theorem sum_outer (hK : Summable K) (N : ℕ) : ∑ j ∈ range N, outer K j = crossing K N := by
  induction N with
  | zero => simp [crossing]
  | succ N ih => rw [sum_range_succ, ih, crossing_succ hK]

/-- The couplings of one point to an interval of length `M` at distance `j`. -/
theorem sum_block_le (hK : Summable K) (M j : ℕ) :
    ∑ i : Fin M, (K (M + j - i) : ℝ) ≤ outer K j := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (K (M + j - i) : ℝ)) M, ← sum_range_reflect]
  refine le_trans (sum_congr rfl fun k hk ↦ ?_).le
    ((summable_shift hK (j + 1)).sum_le_tsum (range M) fun _ _ ↦ NNReal.coe_nonneg _)
  rw [show M + j - (M - 1 - k) = j + 1 + k by have := mem_range.mp hk; omega]

theorem pairEnergy_add_le (hK : Summable K) (M N : ℕ) (σ : Fin M → Bit) (τ : Fin N → Bit) :
    pairEnergy K (M + N) (Fin.append σ τ) ≤
      pairEnergy K M σ + pairEnergy K N τ + crossing K N := by
  have h₁ (i : Fin M) (j : Fin N) : Fin.castAdd N i < Fin.natAdd M j := by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h₃ (i i' : Fin M) : Fin.castAdd N i < Fin.castAdd N i' ↔ i < i' := Iff.rfl
  have h₂ : pairEnergy K (M + N) (Fin.append σ τ) = pairEnergy K M σ + pairEnergy K N τ +
      ∑ i : Fin M, ∑ j : Fin N, (K (M + j - i) : ℝ) * (spin (σ i) * spin (τ j)) := by
    simp only [pairEnergy_eq_ite, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      sum_add_distrib, h₁, (h₁ _ _).not_gt, ite_true, ite_false, sum_const_zero,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_add_left, Fin.natAdd_lt_natAdd_iff, h₃]
    ring
  rw [h₂, ← sum_outer hK, sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine add_le_add le_rfl (sum_le_sum fun j _ ↦ le_trans (sum_le_sum fun i _ ↦ ?_)
    (sum_block_le hK M j))
  exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (spin_mul_spin_le _ _)

theorem logZ_add_le (hK : Summable K) (M N : ℕ) :
    logZ K 0 (M + N) ≤ logZ K 0 M + (logZ K 0 N + crossing K N) := by
  have h₀ (L : ℕ) : 0 < partition K L fun _ ↦ 0 := partition_pos _ _ _
  have h₁ : partition K (M + N) (fun _ ↦ 0) ≤
      partition K M (fun _ ↦ 0) * (partition K N (fun _ ↦ 0) * Real.exp (crossing K N)) := by
    simp only [partition, weight, zero_mul, sum_const_zero, add_zero]
    rw [← (Fin.appendEquiv M N).sum_comp, Fintype.sum_prod_type, sum_mul]
    refine sum_le_sum fun σ _ ↦ ?_
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun τ _ ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add, ← add_assoc]
    exact Real.exp_le_exp.mpr (pairEnergy_add_le hK M N σ τ)
  have h₂ := Real.log_le_log (h₀ _) h₁
  rwa [Real.log_mul (h₀ _).ne' (mul_pos (h₀ _) (Real.exp_pos _)).ne',
    Real.log_mul (h₀ _).ne' (Real.exp_pos _).ne', Real.log_exp] at h₂

theorem logZ_mul_le (hK : Summable K) (m N : ℕ) :
    logZ K 0 (m * N) ≤ m * (logZ K 0 N + crossing K N) := by
  induction m with
  | zero => simp [logZ_zero]
  | succ m ih =>
    rw [add_mul, one_mul]
    push_cast
    linarith [logZ_add_le hK (m * N) N]

theorem sum_plusField (K : ℕ → ℝ≥0) (N : ℕ) (h : ℝ) :
    ∑ i, (plusField K N h i - h) = 2 * ∑ j ∈ range N, outer K j := by
  have h₁ : ∑ i : Fin N, ∑' k : ℕ, (K (N - i + k) : ℝ) = ∑ j ∈ range N, outer K j := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑' k : ℕ, (K (N - i + k) : ℝ)) N, ← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [show N - (N - 1 - j) = j + 1 by have := mem_range.mp hj; omega]
    rfl
  simp only [plusField, add_sub_cancel_left, sum_add_distrib, h₁]
  rw [two_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (outer K) N

theorem full_plusField (K : ℕ → ℝ≥0) (N : ℕ) (h : ℝ) :
    full K N (plusField K N h) = fun σ ↦ full K N (fun _ ↦ h) σ +
      ∑ i, (plusField K N h i - h) * spin (σ i) := by
  funext σ
  simp only [full, sub_mul, sum_sub_distrib]
  ring

/-- Plus spins outside change `log Z` by at most the sum of the couplings to them. -/
theorem log_plus_bounds (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    logZ K h N ≤ Real.log (partition K N (plusField K N h)) ∧
      Real.log (partition K N (plusField K N h)) ≤
        logZ K h N + 2 * ∑ j ∈ range N, outer K j := by
  have h₀ (i : Fin N) : 0 ≤ plusField K N h i - h := by
    rw [plusField, add_sub_cancel_left]
    exact add_nonneg (outer_nonneg K _) (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)
  rw [partition_eq, full_plusField, logZ, partition_eq]
  constructor
  · exact sub_nonneg.mp ((avg_nonneg (full_mem K fun _ ↦ hh) (field_mem h₀)).trans
      (avg_le_log _ _))
  · refine (log_part_mono (D := fun σ ↦ full K N (fun _ ↦ h) σ +
      2 * ∑ j ∈ range N, outer K j) fun σ ↦ add_le_add le_rfl ?_).trans_eq ?_
    · rw [← sum_plusField K N h]
      exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (h₀ i) (spin_le_one _)
    · have h₁ : (part fun σ ↦ full K N (fun _ ↦ h) σ + 2 * ∑ j ∈ range N, outer K j) =
          part (full K N fun _ ↦ h) * Real.exp (2 * ∑ j ∈ range N, outer K j) := by
        rw [part, part, sum_mul]
        exact sum_congr rfl fun _ _ ↦ Real.exp_add _ _
      rw [h₁, Real.log_mul (part_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- The pressure is the same with plus spins outside. -/
theorem tendsto_log_plus (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ ↦ Real.log (partition K N (plusField K N h)) / N) atTop
      (𝓝 (pressure K h)) := by
  have h₁ := (tendsto_logZ hK hh).2
  have h₂ : Tendsto (fun N : ℕ ↦ logZ K h N / N + 2 * ((N : ℝ)⁻¹ * ∑ j ∈ range N, outer K j))
      atTop (𝓝 (pressure K h)) := by
    simpa using h₁.add ((tendsto_outer K).cesaro.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun N ↦ ?_) fun N ↦ ?_
  · exact div_le_div_of_nonneg_right (log_plus_bounds K hh N).1 (Nat.cast_nonneg N)
  · refine (div_le_div_of_nonneg_right (log_plus_bounds K hh N).2 (Nat.cast_nonneg N)).trans_eq
      ?_
    rw [add_div, inv_mul_eq_div, mul_div_assoc]

end PressureLimit

open PressureLimit

/-- In a field `h ≥ 0` the limit in the definition of the pressure exists. -/
theorem tendsto_pressure (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ ↦ Real.log (partition K N fun _ ↦ h) / N) atTop (𝓝 (pressure K h)) :=
  (tendsto_logZ hK hh).2

/-- The deficit does not decrease when the interval grows. -/
theorem deficit_monotone (hK : Summable K) : Monotone (deficit K) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have h₁ := (increment_mono K le_rfl).ge_of_tendsto (tendsto_logZ hK le_rfl).1 N
  change N * pressure K 0 - logZ K 0 N ≤ (N + 1 : ℕ) * pressure K 0 - logZ K 0 (N + 1)
  rw [increment] at h₁
  push_cast
  linarith

/-- The deficit is at most the sum of the couplings between two neighboring half-lines, with at most
`N` pairs at each distance. -/
theorem deficit_le (hK : Summable K) (N : ℕ) : deficit K N ≤ crossing K N := by
  change N * pressure K 0 - logZ K 0 N ≤ crossing K N
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [logZ_zero, crossing]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h₁ : Tendsto (fun m : ℕ ↦ m * N) atTop atTop := tendsto_id.atTop_mul_const' hN
  have h₂ := le_of_tendsto ((tendsto_logZ hK le_rfl).2.comp h₁)
    (b := (logZ K 0 N + crossing K N) / N) ?_
  · rw [le_div_iff₀ hN'] at h₂
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp only [Function.comp_apply]
    push_cast
    rw [div_le_div_iff₀ (mul_pos hm' hN') hN']
    nlinarith [mul_le_mul_of_nonneg_right (logZ_mul_le hK m N) hN'.le]

end StatMech.IsingChain
