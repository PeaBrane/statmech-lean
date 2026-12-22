module

public import StatMech.Percolation.Excess.Line

/-!
# Response of the excess per vertex to a small deletion

Deleting a kernel of small total rate `ℓ` from `K` lowers the excess per vertex by at least
`(θ_K² - ε) ℓ`. The bound `density_response` is used at `h = 2 ℓ`. At this field the clusters of the
sparser kernel are hit with probability at least `θ_K`, and all error terms are `o(1)`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
namespace StatMech.Excess

variable {K H D : ℕ → ℝ≥0} {φ ψ : ℕ → ℝ}

/-- Each point of an interval receives total rate at most `2 ℓ`. -/
theorem degree_le (hD : Summable D) (N : ℕ) (y : Fin N) :
    ∑ e with (interval N).src e = y ∨ (interval N).dst e = y, (rate D N e : ℝ) ≤
      2 * ∑' d, (D (d + 1) : ℝ) := by
  have side (p : IntervalEdge N → Prop) (hp : ∀ e e', p e → p e' →
      separation e = separation e' → e = e') :
      ∑ e with p e, (rate D N e : ℝ) ≤ ∑' d, (D (d + 1) : ℝ) := by
    have hpos (e : IntervalEdge N) : separation e - 1 + 1 = separation e := by
      have : (e.1.1 : ℕ) < e.1.2 := e.2
      unfold separation
      omega
    have hinj : Set.InjOn (fun e : IntervalEdge N ↦ separation e - 1)
        (univ.filter p : Finset (IntervalEdge N)) := fun e he e' he' h ↦ by
      refine hp e e' (mem_filter.mp he).2 (mem_filter.mp he').2 ?_
      have h : separation e - 1 = separation e' - 1 := h
      rw [← hpos e, ← hpos e', h]
    refine le_trans (le_of_eq ?_) ((summable_shift hD).sum_le_tsum
      ((univ.filter p).image fun e ↦ separation e - 1) fun _ _ ↦ NNReal.coe_nonneg _)
    rw [sum_image hinj]
    exact sum_congr rfl fun e _ ↦ by rw [hpos, rate]
  have h₁ := side (fun e ↦ (interval N).src e = y) fun e e' he he' h ↦ by
    have h₂ : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₃ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
    have h₄ : e.1.1 = e'.1.1 := he.trans he'.symm
    unfold separation at h
    exact Subtype.ext (Prod.ext h₄ (Fin.ext (by have := congrArg Fin.val h₄; omega)))
  have h₂ := side (fun e ↦ (interval N).dst e = y) fun e e' he he' h ↦ by
    have h₂ : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₃ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
    have h₄ : e.1.2 = e'.1.2 := he.trans he'.symm
    unfold separation at h
    exact Subtype.ext (Prod.ext (Fin.ext (by have := congrArg Fin.val h₄; omega)) h₄)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  have := NNReal.coe_nonneg (rate D N e)
  by_cases h₃ : (interval N).src e = y <;> by_cases h₄ : (interval N).dst e = y <;>
    simp [h₃, h₄]

/-- An affine comparison of functions of the cluster size passes to the limit over boxes. -/
theorem clusterMean_le_add (hφ : Monotone φ) (hφ₁ : ∀ n, φ n ≤ 1) (hψ : Monotone ψ)
    (hψ₁ : ∀ n, ψ n ≤ 1) {c : ℝ} (h : ∀ n, φ n ≤ ψ n + c) :
    clusterMean K φ ≤ clusterMean K ψ + c := by
  refine le_of_tendsto_of_tendsto' (tendsto_boxMean hφ hφ₁) ((tendsto_boxMean hψ hψ₁).add_const c)
    fun R ↦ ?_
  refine (siteMean_le h _).trans_eq ?_
  rw [siteMean, bitMean_add, bitMean_const]
  rfl

/-- Before the deletion, clusters are large with probability at most the hitting probability of the
clusters after it. In the limit, `θ_K ≤ E_H (1 - exp (-2 ℓ |C|))`. -/
theorem theta_le_hit (hD : Summable D) (hl : 0 < ∑' d, (D (d + 1) : ℝ)) :
    theta (H + D) ≤ clusterMean H (hit (2 * ∑' d, (D (d + 1) : ℝ))) := by
  set c := 2 * ∑' d, (D (d + 1) : ℝ)
  have hc : 0 < c := by positivity
  have hM (M : ℕ) : theta (H + D) ≤ clusterMean H (hit c) + Real.exp (-(c * M)) := by
    refine (theta_le_large _ M).trans (le_of_tendsto_of_tendsto'
      (tendsto_boxMean (large_mono M) (large_le_one M))
      ((tendsto_boxMean (hit_mono hc.le) fun n ↦ (hit_mem_Icc hc.le n).2).add_const _) fun R ↦ ?_)
    exact large_le_hit _ hc.le (rate H _) (rate D _)
      (fun y ↦ by convert degree_le hD _ y) (center R) M
  have ht : Tendsto (fun M : ℕ ↦ clusterMean H (hit c) + Real.exp (-(c * M))) atTop
      (𝓝 (clusterMean H (hit c) + 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_add _
  rw [add_zero] at ht
  exact ge_of_tendsto' ht hM

/-- An elementary inequality: away from `0` and `∞` the difference `exp (-t) - exp (-2 t)` is
large, so the profile at `t` is at least about `1 - exp (-2 t)`. -/
theorem profile_ge {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (n : ℕ) :
    hit (2 * h) n - ε - (Real.exp (1 / ε) + 1) * (hit (2 * h) n - hit h n) ≤ profile h n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [profile, hit, hε.le]
  have ht : 0 < h * n := mul_pos hh (Nat.cast_pos.mpr hn)
  rw [profile_eq hh hn]
  unfold hit
  rw [mul_assoc]
  set t := h * n
  have h₂ : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  have h₁ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₀ := Real.exp_pos (-t)
  have hA := Real.exp_pos (1 / ε)
  have hs : (1 - Real.exp (-t)) / t ≤ 1 := by
    rw [div_le_one ht]
    linarith [Real.add_one_le_exp (-t)]
  rw [h₂]
  by_cases hc : 1 / ε ≤ t
  · have h₃ : (1 - Real.exp (-t)) / t ≤ ε := by
      rw [div_le_iff₀ ht]
      have := (div_le_iff₀ hε).mp hc
      linarith
    nlinarith [mul_nonneg (add_pos hA one_pos).le
      (mul_nonneg h₀.le (sub_nonneg.mpr h₁)), mul_pos h₀ h₀]
  · have h₃ : 1 ≤ Real.exp (1 / ε) * Real.exp (-t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₁)]

/-- Linear functions with a small slope are at most the indicator of large sizes plus a small
error. -/
theorem le_large_add {h : ℝ} (hh : 0 ≤ h) (h₁ : ∀ n, φ n ≤ 1) (h₂ : ∀ n : ℕ, φ n ≤ h * n)
    (M n : ℕ) :
    φ n ≤ large M n + h * M := by
  unfold large
  split_ifs with hn
  · have := h₁ n
    have := mul_nonneg hh (Nat.cast_nonneg (α := ℝ) M)
    linarith
  · have := h₂ n
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (not_le.mp hn).le) hh
    linarith

/-- Response to a deletion with explicit errors. If `P(|C| ≥ M) ≤ θ_K + η` for the denser kernel
`K = H + D`, then the excess per vertex drops by at least `ℓ` times `θ_K²` minus an error that is
small when `η`, `ε` and `ℓ` are. -/
theorem deletion_explicit (hH : Summable H) (hD : Summable D) {ε η : ℝ} (hε : 0 < ε) (M : ℕ)
    (hM : clusterMean (H + D) (large M) ≤ theta (H + D) + η)
    (hl : 0 < ∑' d, (D (d + 1) : ℝ)) :
    (∑' d, (D (d + 1) : ℝ)) * (theta (H + D) ^ 2 - 2 * (η + 2 * (∑' d, (D (d + 1) : ℝ)) * M + ε +
      (Real.exp (1 / ε) + 1) * (η + 4 * (∑' d, (D (d + 1) : ℝ)) * M))) ≤
    density (H + D) - density H := by
  have h₁ := theta_le_hit (H := H) hD hl
  set l := ∑' d, (D (d + 1) : ℝ)
  have hc : 0 < 2 * l := by positivity
  have hc' : 0 < 2 * (2 * l) := by positivity
  have hle : H ≤ H + D := le_self_add
  have hit₁ {c : ℝ} (hc : 0 < c) (n : ℕ) : hit c n ≤ 1 := (hit_mem_Icc hc.le n).2
  -- The probability of being hit at twice the field is still close to `θ_K`.
  have h₂ : clusterMean H (hit (2 * (2 * l))) ≤ theta (H + D) + η + 2 * (2 * l) * M := by
    have h := clusterMean_le_add (K := H + D) (hit_mono hc'.le) (hit₁ hc') (large_mono M)
      (large_le_one M) (le_large_add hc'.le (hit₁ hc') hit_le M)
    linarith [clusterMean_mono_rates (hit_mono hc'.le) (hit₁ hc') hle]
  have h₃ : clusterMean (H + D) (profile (2 * l)) ≤ theta (H + D) + η + 2 * l * M := by
    have h := clusterMean_le_add (K := H + D) (profile_mono hc) (profile_le_one hc.le)
      (large_mono M) (large_le_one M)
      (le_large_add hc.le (profile_le_one hc.le) (profile_le hc.le) M)
    linarith
  have h₄ : clusterMean H (hit (2 * (2 * l))) - ε - (Real.exp (1 / ε) + 1) *
      (clusterMean H (hit (2 * (2 * l))) - clusterMean H (hit (2 * l))) ≤
      clusterMean H (profile (2 * l)) := by
    have ht₁ := tendsto_boxMean (K := H) (hit_mono hc'.le) (hit₁ hc')
    have ht₂ := tendsto_boxMean (K := H) (hit_mono hc.le) (hit₁ hc)
    refine le_of_tendsto_of_tendsto' ((ht₁.sub_const ε).sub ((ht₁.sub ht₂).const_mul _))
      (tendsto_boxMean (profile_mono hc) (profile_le_one hc.le)) fun R ↦ ?_
    refine Eq.trans_le ?_ (siteMean_le (profile_ge hc hε) (center R))
    simp only [siteMean, bitMean_sub, bitMean_const, bitMean_const_mul]
    rfl
  have h₅ : clusterMean H (hit (2 * l)) ≤ clusterMean H (hit (2 * (2 * l))) := by
    refine ciSup_mono (bddAbove_boxMean (hit₁ hc')) fun R ↦ siteMean_le (fun n ↦ ?_) _
    refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) _
    exact mul_le_mul_of_nonneg_right (by linarith) n.cast_nonneg
  have h₆ := density_response hc hH hD
  have hA : 0 < Real.exp (1 / ε) + 1 := by positivity
  have h₇ : theta (H + D) ^ 2 ≤ clusterMean H (hit (2 * l)) ^ 2 :=
    pow_le_pow_left₀ (theta_nonneg _) h₁ 2
  have h₈ : (Real.exp (1 / ε) + 1) *
      (clusterMean H (hit (2 * (2 * l))) - clusterMean H (hit (2 * l))) ≤
      (Real.exp (1 / ε) + 1) * (η + 4 * l * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h₉ : clusterMean (H + D) (profile (2 * l)) - clusterMean H (profile (2 * l)) ≤
      η + 2 * l * M + ε + (Real.exp (1 / ε) + 1) * (η + 4 * l * M) := by linarith
  have h₁₀ := mul_le_mul_of_nonneg_left h₇ hl.le
  have h₁₁ := mul_le_mul_of_nonneg_left h₉ hc.le
  linarith

end StatMech.Excess
