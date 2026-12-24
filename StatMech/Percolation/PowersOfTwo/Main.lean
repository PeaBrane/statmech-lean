module

public import StatMech.Percolation.HeavierKernels.LayerMain
public import StatMech.Percolation.PowersOfTwo.DyadicScales

/-!
# No percolation at the critical point for couplings at the powers of two

Independent percolation on `ℤ`: the pair `{x, y}` is open with probability
`1 - exp (-β J |x - y|)`, and `J` is summable. Write `Φ(N) = ∑ d ≥ 1, min d N * J d`. Suppose that
`2^j J(2^j) ≥ α j^c` for all large `j` and `Φ(2^k) ≤ k^(1 + c) / α` for infinitely many `k`, where
`α, c > 0`. Then percolation at `β` implies percolation at some `β' < β`. So there is no infinite
cluster at the critical point, and the density of the infinite cluster is continuous there. The
first condition alone gives a positive critical point with percolation above it.

The couplings `(j + 1) 2^{-j}` at the distances `2^j`, with no other pairs, satisfy the conditions.

* `exists_lt_theta_pos_of_dyadic`: percolation at a smaller parameter.
* `theta_critical_eq_zero_of_dyadic`, `continuousAt_theta_critical_of_dyadic`: the critical point.
* `critical_pos_of_dyadic`: the transition exists.
* `theta_critical_twoPowers`: the example.

This is Theorem 1.1 of Y. R. Pei, *Continuity at the threshold for one-dimensional percolation with
couplings at the powers of two*, <https://doi.org/10.5281/zenodo.25588683>.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NNReal Filter Topology Finset Classical
open Peapods.LongRange
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

/-- The hypothesis of the theorem: `2^j J(2^j) ≥ α j^c` for all large `j`, and
`Φ(2^k) ≤ k^(1+c) / α` for infinitely many `k`. Nothing is asked of the couplings at other
distances. -/
def DyadicCondition (J : ℕ → ℝ≥0) (α c : ℝ) : Prop :=
  (∀ᶠ j : ℕ in atTop, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) ∧
    ∃ᶠ k : ℕ in atTop, crossing J (2 ^ k) ≤ (k : ℝ) ^ (1 + c) / α

/-- The couplings `J(2^j) = (j + 1) 2^{-j}`, and `J d = 0` if `d` is not a power of two. -/
def twoPowers (d : ℕ) : ℝ≥0 := if 2 ^ Nat.log 2 d = d then (Nat.log 2 d + 1) / d else 0

/-! ## The theorem -/

/-- **Percolation below.** If there is an infinite cluster at `β J`, then also at `β' J` for some
`β' < β`. -/
theorem exists_lt_theta_pos_of_dyadic (hJ : Summable J) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : DyadicCondition J α c) {β : ℝ≥0} (hθ : 0 < theta (β • J)) :
    ∃ β' < β, 0 < theta (β' • J) := by
  obtain ⟨b₀, hb₀⟩ := exists_lt_theta_pos_of_goodScales hθ
  have hb : 4 * c + 17 ≤ (max b₀ ⌈4 * c + 17⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨q, C₀, hev⟩ := DyadicScales.eventually_goodScales hJ (Criterion.pos_of_theta_pos hθ)
    hα hc hb h.1
  exact hb₀ J β q _ C₀ (le_max_left _ _) le_rfl
    ((h.2.and_eventually hev).mono fun k hk ↦ hk.2 hk.1)

/-- The transition exists: the critical point is positive and percolation occurs above it. -/
theorem critical_pos_of_dyadic (hJ : Summable J) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, α * (j : ℝ) ^ c ≤ 2 ^ j * J (2 ^ j)) :
    0 < (kernel J hJ).critical ∧ ∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β := by
  obtain ⟨β, hβ, hθ⟩ := exists_theta_pos_of_log_pow hJ one_pos (by
    filter_upwards [h, ScaleBounds.eventually_log_pow_le (1 / α) 5 hc] with j h₁ h₂
    rw [one_div_mul_eq_div, div_le_iff₀' hα] at h₂
    linarith)
  refine ⟨(kernel J hJ).critical_pos ⟨β, hβ, hθ⟩ ?_, β, hβ, hθ⟩
  by_contra hno
  have h₀ : (kernel J hJ).theta β = 0 := (kernel J hJ).theta_eq_zero (by
    have := mul_nonneg (le_max_right β 0) (sub_nonneg.mpr (not_lt.mp hno))
    linarith)
  exact hθ.ne' h₀

/-- **No infinite cluster at the critical point.** -/
theorem theta_critical_eq_zero_of_dyadic (hJ : Summable J) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : DyadicCondition J α c) : (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  by_contra hne
  have hpos := (critical_pos_of_dyadic hJ hα hc h.1).1
  have hθ : 0 < theta ((kernel J hJ).critical.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal _ hpos.le]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨β', hβ', hθ'⟩ := exists_lt_theta_pos_of_dyadic hJ hα hc h hθ
  rw [theta_smul hJ] at hθ'
  have h₁ := (kernel J hJ).critical_le β'.2 hθ'
  exact absurd (Real.lt_toNNReal_iff_coe_lt.mp hβ') (not_lt.mpr h₁)

/-- The density is continuous at the critical point. -/
theorem continuousAt_theta_critical_of_dyadic (hJ : Summable J) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : DyadicCondition J α c) :
    ContinuousAt (kernel J hJ).theta (kernel J hJ).critical :=
  continuousAt_theta_critical hJ (critical_pos_of_dyadic hJ hα hc h.1).1
    (theta_critical_eq_zero_of_dyadic hJ hα hc h)

/-! ## The example -/

theorem twoPowers_two_pow (j : ℕ) : twoPowers (2 ^ j) = (j + 1) / 2 ^ j := by
  rw [twoPowers, Nat.log_pow one_lt_two, ite_eq_left rfl]
  push_cast
  rfl

theorem twoPowers_eq_zero {d : ℕ} (hd : ∀ j, d ≠ 2 ^ j) : twoPowers d = 0 :=
  ite_eq_right fun h ↦ hd _ h.symm

theorem summable_linear_geometric : Summable fun j : ℕ ↦ ((j : ℝ) + 1) / 2 ^ j := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := 1 / 2) (by rw [Real.norm_of_nonneg] <;> norm_num)
  have h₂ := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine (h₁.add h₂).congr fun j ↦ ?_
  rw [pow_one, one_div, inv_pow]
  ring

theorem summable_twoPowers : Summable twoPowers := by
  refine ((Nat.pow_right_injective le_rfl).summable_iff fun d hd ↦ ?_).mp ?_
  · exact twoPowers_eq_zero fun j h ↦ hd ⟨j, h.symm⟩
  · refine NNReal.summable_coe.mp (summable_linear_geometric.congr fun j ↦ ?_)
    rw [Function.comp_apply, twoPowers_two_pow]
    push_cast
    rfl

/-- `Φ(2^k)` for the example, as a sum over the powers of two. -/
theorem crossing_twoPowers (N : ℕ) : crossing twoPowers N =
    ∑' j : ℕ, ((min (2 ^ j) N : ℕ) : ℝ) * (((j : ℝ) + 1) / 2 ^ j) := by
  let g (j : ℕ) : ℕ := 2 ^ j - 1
  have hg₁ (j : ℕ) : g j + 1 = 2 ^ j := Nat.sub_add_cancel Nat.one_le_two_pow
  have hg : Function.Injective g := fun i j h ↦
    Nat.pow_right_injective le_rfl (by
      change 2 ^ i = 2 ^ j
      rw [← hg₁ i, ← hg₁ j, h])
  have h := hg.tsum_eq (f := fun d : ℕ ↦ ((min (d + 1) N : ℕ) : ℝ) * (twoPowers (d + 1) : ℝ))
    (Function.support_subset_iff'.mpr fun d hd ↦ by
      rw [twoPowers_eq_zero fun j h ↦ hd ⟨j, by have := hg₁ j; omega⟩]
      simp)
  rw [crossing, ← h]
  refine tsum_congr fun j ↦ ?_
  rw [hg₁, twoPowers_two_pow]
  push_cast
  rfl

theorem crossing_twoPowers_le (k : ℕ) : crossing twoPowers (2 ^ k) ≤
    (k + 1) ^ 2 + (k + 2) * ∑' j : ℕ, ((j : ℝ) + 1) / 2 ^ j := by
  let f (j : ℕ) : ℝ := ((min (2 ^ j) (2 ^ k) : ℕ) : ℝ) * (((j : ℝ) + 1) / 2 ^ j)
  have hf₀ (j : ℕ) : 0 ≤ f j := by positivity
  have hle₁ (j : ℕ) : f j ≤ (j : ℝ) + 1 := by
    have h₁ : ((min (2 ^ j) (2 ^ k) : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast min_le_left _ _
    calc f j ≤ 2 ^ j * (((j : ℝ) + 1) / 2 ^ j) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by field_simp
  have hle₂ (j : ℕ) : f (j + (k + 1)) ≤ (k + 2) * (((j : ℝ) + 1) / 2 ^ j) := by
    have h₁ : ((min (2 ^ (j + (k + 1))) (2 ^ k) : ℕ) : ℝ) ≤ 2 ^ k := by
      exact_mod_cast min_le_right _ _
    have h₂ : (((j + (k + 1) : ℕ) : ℝ) + 1) ≤ (k + 2) * ((j : ℝ) + 1) := by
      push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
        mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h₃ : (2 : ℝ) ^ (j + (k + 1)) = 2 ^ k * (2 * 2 ^ j) := by ring
    calc f (j + (k + 1)) ≤ 2 ^ k * ((k + 2) * ((j : ℝ) + 1) / (2 ^ k * (1 * 2 ^ j))) := by
          simp only [f]
          rw [h₃]
          gcongr
          norm_num
      _ = _ := by field_simp
  have hs : Summable f := summable_linear_geometric.mul_left (2 ^ k : ℝ) |>.of_nonneg_of_le hf₀
    fun j ↦ by
      have h₁ : ((min (2 ^ j) (2 ^ k) : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast min_le_right _ _
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  rw [crossing_twoPowers]
  change ∑' j, f j ≤ _
  rw [← hs.sum_add_tsum_nat_add (k + 1), ← _root_.tsum_mul_left]
  refine add_le_add ?_ (((_root_.summable_nat_add_iff (k + 1)).mpr hs).tsum_le_tsum hle₂
    (summable_linear_geometric.mul_left _))
  have h₁ : ∑ j ∈ range (k + 1), f j ≤ ∑ _j ∈ range (k + 1), ((k : ℝ) + 1) :=
    sum_le_sum fun j hj ↦ (hle₁ j).trans (by
      have : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      linarith)
  refine h₁.trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The example satisfies the hypothesis with `c = 1`. -/
theorem dyadicCondition_twoPowers : ∃ α : ℝ, 0 < α ∧ DyadicCondition twoPowers α 1 := by
  set S := ∑' j : ℕ, ((j : ℝ) + 1) / 2 ^ j with hS
  have hS₀ : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
  refine ⟨1 / (4 + 3 * S), by positivity, .of_forall fun j ↦ ?_, Eventually.frequently ?_⟩
  · have h₁ : 1 / (4 + 3 * S) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h₂ : (2 : ℝ) ^ j * (twoPowers (2 ^ j) : ℝ) = j + 1 := by
      rw [twoPowers_two_pow]
      push_cast
      field_simp
    rw [h₂, Real.rpow_one]
    have h₃ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine (crossing_twoPowers_le k).trans ?_
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, div_div_eq_mul_div, div_one]
    nlinarith [mul_nonneg hS₀ (sub_nonneg.mpr hk₁)]

/-- The earlier criteria do not apply: `d² J d` does not tend to infinity. -/
theorem not_tendsto_twoPowers :
    ¬ Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * twoPowers d) atTop atTop := fun h ↦ by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.eventually_ge_atTop 1)
  have h₁ := hm (2 * m + 3) (by omega)
  have h₂ : twoPowers (2 * m + 3) = 0 := twoPowers_eq_zero fun j hj ↦ by
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [pow_succ] at hj
      omega
  rw [h₂] at h₁
  norm_num at h₁

/-- The example has a phase transition, without an infinite cluster at the critical point. -/
theorem theta_critical_twoPowers :
    0 < (kernel twoPowers summable_twoPowers).critical ∧
      (∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel twoPowers summable_twoPowers).theta β) ∧
      (kernel twoPowers summable_twoPowers).theta
        (kernel twoPowers summable_twoPowers).critical = 0 := by
  obtain ⟨α, hα, h⟩ := dyadicCondition_twoPowers
  have h₁ := critical_pos_of_dyadic summable_twoPowers hα one_pos h.1
  exact ⟨h₁.1, h₁.2, theta_critical_eq_zero_of_dyadic summable_twoPowers hα one_pos h⟩

end StatMech.Excess
