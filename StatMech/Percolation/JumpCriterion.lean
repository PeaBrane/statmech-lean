module

public import StatMech.Percolation.CriticalDensity.RightContinuity
public import StatMech.Percolation.JumpCriterion.Growth
public import StatMech.Percolation.JumpCriterion.Scales

/-!
# A criterion for a discontinuous percolation transition on the line

Open each pair `{x, y}` of integers independently with probability `1 - exp (-J |x - y|)`, where `J`
is summable. Let `Φ(N) = ∑ d ≥ 1, min d N * J d` be the total rate between an interval of `N` points
and one side of it, and let `C₋` be the lower limit of `Φ(N) / log N`. If the density `θ` of the
infinite cluster is positive, then `C₋ θ² ≥ 1`. So the transition, if there is one, is discontinuous
unless `Φ(N) / log N → ∞`. No regularity of `J` is assumed.

* `one_le_lowerGrowth_mul_theta_sq`: the bound `C₋ θ² ≥ 1`.
* `theta_jump`: the jump at the critical point.
* `tendsto_of_theta_critical_eq_zero`: a continuous transition needs `Φ(N) / log N → ∞`.
* `exists_recursion`, `exists_good_scales`: the two steps of the proof.

This is Theorem 1.1, Corollary 1.2 and Proposition 3.1 of Y. R. Pei, *A criterion for discontinuous
transitions in one-dimensional percolation, Ising and Potts models*,
[doi:10.5281/zenodo.25583536](https://doi.org/10.5281/zenodo.25583536), for independent percolation.
The paper proves them for the random-cluster model with any `q ≥ 1`. Here only `q = 1` is treated.
The averaging over scales follows Wang, Li, Chen and Yao, arXiv:2611.41391.

If `C₋ θ² < 1`, the recursion bounds the probability `p(n)` that a block of `6 n` points is not
crossed. Its costs are increments of `Φ`, so they are small on average along scales at which `Φ` is
small. At infinitely many scales `n` both `p(n)` is bounded below and few long pairs are open near a
block. There an interval is left by no path with probability bounded below. This contradicts the
existence of an infinite cluster.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal ENNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.Excess.Lower StatMech.Excess.Jump
namespace StatMech.Excess

variable {J K : ℕ → ℝ≥0}

namespace Jump

/-- An interval meets an infinite cluster with probability at most
`1 - exp (-72 (Φ(n) - Φ(n / 2))) p(n)²`. -/
theorem real_meets_le_crossing (hK : Summable K) {n : ℕ} (hn : Even n) :
    (lawZ K).real (Meets n) ≤
      1 - Real.exp (-(72 * (crossing K n - crossing K (n / 2)))) * missProb K n ^ 2 := by
  refine real_meets_le fun M ↦ ?_
  have hf (c : ℤ) : ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ)) (Crossed n c)ᶜ :=
    (finite_crossed n c).imp fun _ h ↦ h.compl
  have ha (c : ℤ) : Antitone fun ω ↦ ω ∈ (Crossed n c)ᶜ := fun _ _ h ↦ mt (crossed_mono n c h)
  have hp (c : ℤ) : missProb K n = (lawZ K).real (Crossed n c)ᶜ := by
    rw [missProb_eq, probReal_compl_eq_one_sub (measurableSet_of_finite (finite_crossed n c)),
      real_crossed K n c]
  have h₁ : missProb K n ^ 2 ≤ (lawZ K).real ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ) := by
    rw [sq]
    nth_rw 1 [hp (6 * n)]
    rw [hp (-6 * n)]
    exact harris_inter (hf _) (hf _) (ha _) (ha _)
  have hf₂ : ∃ J : Finset (Sym2 ℤ), Det (J : Set (Sym2 ℤ))
      ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ) := by
    obtain ⟨J₁, h₁⟩ := hf (6 * n)
    obtain ⟨J₂, h₂⟩ := hf (-6 * n)
    exact ⟨J₁ ∪ J₂, .inter (h₁.mono (by simp)) (h₂.mono (by simp))⟩
  have h₂ := harris_inter (p := fun e ↦ openProb (K (gap e))) (finite_quiet n M (9 * n) 0) hf₂
    (quiet_anti _ _ _ _) fun _ _ h hω ↦ ⟨ha _ h hω.1, ha _ h hω.2⟩
  have h₃ : Real.exp (-(72 * (crossing K n - crossing K (n / 2)))) ≤
      (lawZ K).real (Quiet n M (9 * n) 0) := by
    refine le_trans (le_of_eq ?_) (quiet_ge_crossing hK hn M 9 0)
    norm_num
  have h₄ := (mul_le_mul h₃ h₁ (sq_nonneg _) measureReal_nonneg).trans h₂
  have hm := (measurableSet_of_finite (finite_quiet n M (9 * n) 0)).inter
    (measurableSet_of_finite hf₂)
  have h₅ : (lawZ K).real (Out n M) ≤ (lawZ K).real (Quiet n M (9 * n) 0 ∩
      ((Crossed n (6 * n))ᶜ ∩ (Crossed n (-6 * n))ᶜ))ᶜ :=
    measureReal_mono fun ω hω h ↦ not_out h.1 h.2.1 h.2.2 hω
  rw [probReal_compl_eq_one_sub hm] at h₅
  exact h₅.trans (sub_le_sub_left h₄ _)

/-- If `Φ(N) ≤ C log N` for infinitely many `N`, then `Φ(2 ^ m) ≤ C (m + 1) log 2` for infinitely
many `m`. -/
theorem frequently_two_pow (hK : Summable K) {C : ℝ}
    (hC : ∃ᶠ N : ℕ in atTop, crossing K N ≤ C * Real.log N) :
    ∃ᶠ m : ℕ in atTop, crossing K (2 ^ m) ≤ C * ((m + 1) * Real.log 2) := by
  refine frequently_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN, h⟩ := frequently_atTop.mp hC (2 ^ (M + 1))
  have hN₂ : 2 ≤ N := (Nat.le_self_pow M.succ_ne_zero 2).trans hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN₂)
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((crossing_nonneg K N).trans h) hlog
  refine ⟨Nat.log 2 N, (Nat.le_succ M).trans (Nat.le_log_of_pow_le one_lt_two hN), ?_⟩
  refine ((crossing_mono hK (Nat.pow_log_le_self 2 (by omega))).trans h).trans
    (mul_le_mul_of_nonneg_left ?_ hC₀)
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by positivity) h₁
  rwa [Real.log_pow, Nat.cast_add_one] at h₂

end Jump

/-- **The bound from a single sequence of scales.** If `Φ(N) ≤ C log N` for infinitely many `N`,
then `θ = 0` or `C θ² ≥ 1`. -/
theorem one_le_mul_theta_sq_of_frequently (hK : Summable K) {C : ℝ}
    (hC : ∃ᶠ N : ℕ in atTop, crossing K N ≤ C * Real.log N) (hθ : 0 < theta K) :
    1 ≤ C * theta K ^ 2 := by
  by_contra! hlt
  have hc : Continuous fun s : ℝ ↦ (1 + s) * (theta K + s) ^ 2 * C := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, one_mul] at ht
  rw [mul_comm] at hlt
  obtain ⟨s, h, hs⟩ := ((ht.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  obtain ⟨n₀, hn₀⟩ := exists_recursion hK (lt_add_of_pos_right (theta K) hs) hs
  have hhalf {j : ℕ} (hj : 1 ≤ j) : Even (2 ^ j) ∧ 2 ^ j / 2 = 2 ^ (j - 1) :=
    ⟨(Nat.even_pow' (by omega)).mpr even_two, Nat.pow_div hj two_pos⟩
  obtain ⟨L, A, hgood⟩ := exists_good_scales (φ := fun j ↦ crossing K (2 ^ j))
    (p := fun j ↦ missProb K (2 ^ j)) (a := (1 + s) * (theta K + s) ^ 2) (C := C)
    (fun i j hij ↦ crossing_mono hK (Nat.pow_le_pow_right two_pos hij)) (crossing_nonneg K _)
    (by positivity) h (fun j ↦ missProb_pos K _) (frequently_two_pow hK hC) fun L hL ↦ by
      filter_upwards [eventually_ge_atTop (n₀ + 1)] with j hj
      have h₁ := hn₀ (2 ^ L) ((by norm_num : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos hL))
        (2 ^ j) ((by omega : n₀ ≤ j).trans Nat.lt_two_pow_self.le) (hhalf (by omega)).1
      rw [(hhalf (by omega)).2, ← pow_add, add_comm L j] at h₁
      exact_mod_cast h₁
  -- an interval is left by no path with probability bounded below
  set δ := Real.exp (-(72 * A)) * (1 / 2 ^ L) ^ 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_meets hθ).eventually_const_lt (sub_lt_self 1 hδ))
  obtain ⟨j, hj, hp, hA⟩ := frequently_atTop.mp hgood (N + 1)
  have h₁ := hN (2 ^ j) ((by omega : N ≤ j).trans Nat.lt_two_pow_self.le)
  have h₂ := real_meets_le_crossing hK (hhalf (by omega : 1 ≤ j)).1
  rw [(hhalf (by omega)).2] at h₂
  have h₃ : δ ≤ Real.exp (-(72 * (crossing K (2 ^ j) - crossing K (2 ^ (j - 1))))) *
      missProb K (2 ^ j) ^ 2 :=
    mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (pow_le_pow_left₀ (by positivity) hp 2)
      (by positivity) (Real.exp_pos _).le
  linarith

/-- **A lower bound for the density.** Percolation on `ℤ` with summable rates `K` has density
`θ = 0` or `C₋ θ² ≥ 1`, where `C₋` is the lower limit of `Φ(N) / log N`. -/
theorem one_le_lowerGrowth_mul_theta_sq (hK : Summable K) (hθ : 0 < theta K) :
    1 ≤ lowerGrowth K * ENNReal.ofReal (theta K) ^ 2 := by
  have hle : ENNReal.ofReal (theta K ^ 2)⁻¹ ≤ lowerGrowth K := by
    by_contra! h
    obtain ⟨c, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have h₃ := one_le_mul_theta_sq_of_frequently hK (frequently_of_lowerGrowth_lt h₁) hθ
    have h₄ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h₂
    rw [← one_div, lt_div_iff₀ (by positivity)] at h₄
    exact absurd h₃ (not_le.mpr h₄)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (theta K ^ 2)⁻¹ * ENNReal.ofReal (theta K) ^ 2 := by
        rw [← ENNReal.ofReal_pow hθ.le, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul_left hle _

/-- There is no infinite cluster if `C₋ < 1`. -/
theorem theta_eq_zero_of_lowerGrowth_lt_one (hK : Summable K) (h : lowerGrowth K < 1) :
    theta K = 0 := by
  by_contra h₀
  have h₁ := one_le_lowerGrowth_mul_theta_sq hK ((theta_nonneg K).lt_of_ne' h₀)
  have h₂ : ENNReal.ofReal (theta K) ^ 2 ≤ 1 :=
    pow_le_one₀ zero_le (ENNReal.ofReal_le_one.mpr (theta_le_one K))
  exact absurd (h₁.trans (mul_le_of_le_one_right' h₂)) (not_le.mpr h)

/-- At the critical point `β_c C₋ θ(β_c)² ≥ 1`, if percolation occurs at some `β` and `C₋ < ∞`. -/
theorem one_le_critical_mul_lowerGrowth (hJ : Summable J)
    (hperc : ∃ β, 0 ≤ β ∧ 0 < (kernel J hJ).theta β) (hC : lowerGrowth J ≠ ⊤) :
    1 ≤ (kernel J hJ).critical * (lowerGrowth J).toReal *
      (kernel J hJ).theta (kernel J hJ).critical ^ 2 := by
  set k := kernel J hJ
  set c := (lowerGrowth J).toReal
  have h₀ : 0 ≤ k.critical := Real.sInf_nonneg fun _ h ↦ h.1
  have hθ {b : ℝ} (hb : 0 ≤ b) : k.theta b = theta (b.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal b hb]
  have habove (β : ℝ) (hβ : k.critical < β) : 1 ≤ β * c * k.theta β ^ 2 := by
    obtain ⟨β₀, ⟨hβ₀, hpos⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := {β : ℝ | 0 ≤ β ∧ 0 < k.theta β}) hperc hβ
    have hβ' : 0 ≤ β := h₀.trans hβ.le
    rw [hθ hβ₀] at hpos
    rw [hθ hβ']
    have h := one_le_lowerGrowth_mul_theta_sq (hJ.mul_left β.toNNReal) (hpos.trans_le
      (RightContinuity.theta_mono_rates fun d ↦
        mul_le_mul_left (Real.toNNReal_le_toNNReal hlt.le) _))
    change 1 ≤ lowerGrowth (β.toNNReal • J) * ENNReal.ofReal (theta (β.toNNReal • J)) ^ 2 at h
    rw [lowerGrowth_smul, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_pow (theta_nonneg _)] at h
    change 1 ≤ ENNReal.ofReal β * _ * _ at h
    rwa [← ENNReal.ofReal_mul hβ', ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal] at h
  have hc : Tendsto (fun β ↦ β * c * k.theta β ^ 2) (𝓝[>] k.critical)
      (𝓝 (k.critical * c * k.theta k.critical ^ 2)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const c).mul
      (((continuousWithinAt_theta hJ h₀).mono Set.Ioi_subset_Ici_self).pow 2)
  exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono habove)

/-- **The transition is discontinuous.** Let `J` be summable with `C₋ < ∞`, and suppose that
percolation occurs at some `β`. Then `C₋ > 0`, the critical point `β_c` is positive, the density is
`0` below `β_c`, and at `β_c` it is at least `(β_c C₋)^{-1/2} > 0`. -/
theorem theta_jump (hJ : Summable J) (hperc : ∃ β, 0 ≤ β ∧ 0 < (kernel J hJ).theta β)
    (hC : lowerGrowth J ≠ ⊤) :
    0 < lowerGrowth J ∧ 0 < (kernel J hJ).critical ∧
      (∀ β, 0 ≤ β → β < (kernel J hJ).critical → (kernel J hJ).theta β = 0) ∧
      0 < (√((kernel J hJ).critical * (lowerGrowth J).toReal))⁻¹ ∧
      (√((kernel J hJ).critical * (lowerGrowth J).toReal))⁻¹ ≤
        (kernel J hJ).theta (kernel J hJ).critical := by
  have h := one_le_critical_mul_lowerGrowth hJ hperc hC
  set k := kernel J hJ
  set c := (lowerGrowth J).toReal with hc
  have hc₀ : 0 ≤ c := ENNReal.toReal_nonneg
  have h₀ : 0 ≤ k.critical := Real.sInf_nonneg fun _ h ↦ h.1
  have hx : 0 < k.critical * c := by
    refine (mul_nonneg h₀ hc₀).lt_of_ne fun h₁ ↦ ?_
    rw [← h₁, zero_mul] at h
    exact absurd h (by norm_num)
  have hs : 0 < √(k.critical * c) := Real.sqrt_pos.mpr hx
  refine ⟨?_, pos_of_mul_pos_left hx hc₀, fun β hβ hlt ↦ ?_, inv_pos.mpr hs, ?_⟩
  · refine pos_iff_ne_zero.mpr fun h₁ ↦ ?_
    simp [hc, h₁] at hx
  · by_contra h₁
    have h₂ : β ∈ {β : ℝ | 0 ≤ β ∧ 0 < k.theta β} := ⟨hβ, measureReal_nonneg.lt_of_ne' h₁⟩
    have h₃ : BddBelow {β : ℝ | 0 ≤ β ∧ 0 < k.theta β} := ⟨0, fun _ h ↦ h.1⟩
    exact absurd (csInf_le h₃ h₂) (not_le.mpr hlt)
  · have hθ : 0 ≤ k.theta k.critical := measureReal_nonneg
    rw [inv_le_iff_one_le_mul₀ hs, ← one_le_sq_iff₀ (by positivity), mul_pow, Real.sq_sqrt hx.le]
    linarith

/-- A continuous transition needs `Φ(N) / log N → ∞`: if there is a transition and its density is
`0` at the critical point, then `Φ(N) / log N` tends to infinity. -/
theorem tendsto_of_theta_critical_eq_zero (hJ : Summable J)
    (hperc : ∃ β, 0 ≤ β ∧ 0 < (kernel J hJ).theta β)
    (h : (kernel J hJ).theta (kernel J hJ).critical = 0) :
    Tendsto (fun N : ℕ ↦ crossing J N / Real.log N) atTop atTop := by
  refine lowerGrowth_eq_top_iff.mp (by_contra fun hC ↦ ?_)
  obtain ⟨-, -, -, h₁, h₂⟩ := theta_jump hJ hperc hC
  linarith

end StatMech.Excess
