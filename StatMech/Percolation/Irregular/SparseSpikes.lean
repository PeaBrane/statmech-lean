module

public import StatMech.Percolation.Irregular.Spikes

/-!
# No percolation at the critical point for couplings with sparse spikes

Let `J` be summable with `d² J d → ∞`. Let `S` be a set of distances with `n ≥ m ^ (1 + a)` for all
`m < n` in `S`, and let `d² J d ≤ (log d) ^ C` for all large `d` outside `S`. There is no infinite
cluster at the critical point, and the density is continuous there, in two cases.

* `J d ≤ d ^ (-1 + o(1))` on `S` (`SparseSpikes`, `theta_critical_eq_zero_of_sparseSpikes`).
* `J d ≤ d ^ (-1 + σ)` on `S` with `1 + 3 σ < (1 + a) (1 - σ)`. In this case the couplings have
  good stretches (`goodStretches_of_sparse`), and the first case follows from it.

The good stretches are between a distance `D` in `S` and `N = D ^ ((1 + a) (1 - σ))`. There `Φ(D)`
is at most `D ^ (σ + o(1))`, and the distances in `S` above `D` contribute a bounded sum.

This is Theorem 1.1 of Y. R. Pei, *Continuity for one-dimensional percolation with irregular
couplings heavier than the inverse square*, <https://doi.org/10.5281/zenodo.25610510>.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

namespace Travel
open Chain (lg)
open Jump (crossing_nonneg)

variable {J : ℕ → ℝ≥0} {S : Set ℕ} {a σ : ℝ}

theorem tendsto_natCast_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r) atTop atTop :=
  (_root_.tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

/-- Powers of the logarithm are small compared with powers. -/
theorem eventually_log_rpow_le (c : ℝ) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ c ≤ x * (n : ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_rpow_atTop c hr).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hx
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn₀
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) r)).mp hn

/-- The bound for `Φ(D)` at the distances of `S`. -/
theorem Spiky.eventually_crossing_le {n₀ : ℕ} (h : Spiky J S a σ n₀) (hJ : Summable J)
    (hσ : 0 ≤ σ) (hτ : 1 ≤ (1 + a) * (1 - σ)) {c δ : ℝ} (hδ : 0 < δ)
    (hbulk : ∀ᶠ N : ℕ in atTop, crossing (onSet Sᶜ J) N ≤ Real.log N ^ c) :
    ∀ᶠ D : ℕ in atTop, D ∈ S → crossing J D ≤ (D : ℝ) ^ (σ + δ) := by
  set A := ∑ d ∈ range n₀, ((d + 1 : ℕ) : ℝ) * onSet S J (d + 1) with hA
  have hσδ : 0 < σ + δ := by linarith
  filter_upwards [hbulk, eventually_log_rpow_le c hσδ (show (0 : ℝ) < 1 / 3 by norm_num),
    (tendsto_natCast_rpow hσδ).eventually_ge_atTop (3 * (A + spikeConst σ)),
    (tendsto_lg_div_rpow hδ).eventually_le_const (show (0 : ℝ) < 1 / 3 by norm_num),
    eventually_ge_atTop n₀] with D h₁ h₂ h₃ h₄ h₅ hDS
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast h.one_le.trans h₅
  have hD₀ : (0 : ℝ) < D := by linarith
  have h₆ : crossing J D = crossing (onSet Sᶜ J) D + crossing (onSet S J) D := by
    rw [← crossing_add (summable_onSet hJ _) (summable_onSet hJ _), onSet_add]
  have h₇ : longPart (onSet S J) D D ≤ spikeConst σ := by
    refine h.longPart_le h₅ hDS ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hD₁ hτ
  have h₈ : (lg D : ℝ) * (D : ℝ) ^ σ ≤ 1 / 3 * (D : ℝ) ^ (σ + δ) := by
    rw [div_le_iff₀ (by positivity)] at h₄
    rw [Real.rpow_add hD₀]
    have := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (D : ℝ) ^ σ by positivity)
    linarith
  have h₉ := h.low_le hσ D
  rw [h₆, crossing_eq (summable_onSet hJ S)]
  linarith

/-- The exponential factor is small compared with a power. -/
theorem eventually_exp_le {δ τ : ℝ} (hδ : 0 < δ) (_ : 0 < τ) : ∀ᶠ D : ℕ in atTop,
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (D : ℝ) ^ τ →
      Real.exp (Real.log N ^ (1 / 2 : ℝ)) ≤ (D : ℝ) ^ δ := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (τ / δ ^ 2), eventually_gt_atTop 0] with D h₁ h₂ N hN h₃
  have h₁ : τ / δ ^ 2 ≤ Real.log D := h₁
  have hD₀ : (0 : ℝ) < D := Nat.cast_pos.mpr h₂
  have hlD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₄ : Real.log N ≤ τ * Real.log D := by
    rw [← Real.log_rpow hD₀]
    exact Real.log_le_log (Nat.cast_pos.mpr hN) h₃
  rw [Real.rpow_def_of_pos hD₀, ← Real.sqrt_eq_rpow]
  refine Real.exp_le_exp.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, h₄.trans ?_⟩)
  rw [div_le_iff₀ (by positivity)] at h₁
  have := mul_le_mul_of_nonneg_right h₁ hlD
  linarith

/-- **Good stretches.** The couplings at the distances of the sparse set `S` can be as large as
`d ^ (-1 + σ)`. -/
theorem goodStretches_of_sparse (hJ : Summable J) {C : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσa : 1 + 3 * σ < (1 + a) * (1 - σ))
    (hsparse : ∀ m ∈ S, ∀ n ∈ S, m < n → (m : ℝ) ^ (1 + a) ≤ n)
    (hspike : ∀ᶠ d : ℕ in atTop, d ∈ S → (J d : ℝ) ≤ (d : ℝ) ^ (-1 + σ))
    (hbulk : ∀ᶠ d : ℕ in atTop, d ∉ S → (d : ℝ) ^ 2 * J d ≤ Real.log d ^ C) :
    ∃ C' ε : ℝ, 0 < ε ∧ GoodStretches J C' ε := by
  by_cases hS : S.Infinite
  swap
  · -- Without spikes the case `D = 1` is enough.
    have h₁ : ∀ᶠ d : ℕ in atTop, d ∉ S := by
      rw [← Nat.cofinite_eq_atTop]
      exact (Set.not_infinite.mp hS).compl_mem_cofinite
    obtain ⟨c, -, hc⟩ := Travel.eventually_crossing_le hJ (h₁.mp hbulk)
    exact ⟨c, goodStretches_of_crossing_le hJ hc.frequently⟩
  set τ := (1 + a) * (1 - σ) with hτ
  set δ := (τ - 1 - 3 * σ) / 6 with hδ
  have hδ₀ : 0 < δ := by rw [hδ]; linarith
  have hτδ : τ = 1 + 3 * σ + 6 * δ := by rw [hδ]; ring
  have hτ₀ : 0 < τ := by linarith
  have hσ₁ : σ < 1 := by
    by_contra! h
    have : (1 + a) * (1 - σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hspike
  obtain ⟨n₂, hn₂, hn₃⟩ := (((tendsto_natCast_rpow ha).eventually_ge_atTop 2).and
    (eventually_ge_atTop (max n₁ 1))).exists
  have h : Spiky J S a σ n₂ := ⟨ha, hσ₁, (le_max_right _ _).trans hn₃, hn₂, hsparse,
    fun d hd ↦ hn₁ d (((le_max_left _ _).trans hn₃).trans hd)⟩
  have hbulk' : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 * onSet Sᶜ J d ≤ Real.log d ^ C := by
    filter_upwards [hbulk] with d hd
    by_cases h₁ : d ∈ S
    · rw [onSet, ite_eq_right (Set.notMem_compl_iff.mpr h₁), NNReal.coe_zero, mul_zero]
      exact Real.rpow_nonneg (Real.log_natCast_nonneg d) C
    · rw [onSet, ite_eq_left (Set.mem_compl h₁)]
      exact hd h₁
  obtain ⟨c, hc₀, hc⟩ := Travel.eventually_crossing_le (summable_onSet hJ _) hbulk'
  -- The lengths `N`.
  let L (D : ℕ) : ℕ := ⌊(D : ℝ) ^ τ⌋₊
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_natCast_rpow hτ₀)
  have hlogL := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)
  refine ⟨c + 1, 1 / 2, by norm_num, hL.frequently ((((Nat.frequently_atTop_iff_infinite
    (p := (· ∈ S))).mpr hS).and_eventually ((h.eventually_crossing_le hJ hσ.le (by linarith) hδ₀
      hc).and ((eventually_exp_le hδ₀ hτ₀).and ((hL.eventually hc).and
        ((hlogL.eventually_ge_atTop (1 + spikeConst σ)).and
          (((tendsto_natCast_rpow (show 0 < 2 * δ by linarith)).eventually_ge_atTop 2).and
            (eventually_ge_atTop (max n₂ 2)))))))).mono
              fun D ⟨hDS, h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ?_)⟩
  obtain ⟨h₆, h₇⟩ := max_le_iff.mp h₆
  have h₁ := h₁ hDS
  have h₇' : (2 : ℝ) ≤ D := by exact_mod_cast h₇
  have hD₀ : (0 : ℝ) < D := by linarith
  -- The size of `N = L D`.
  set P := (D : ℝ) ^ (τ - 2 * δ) with hP
  have hPD : (D : ℝ) ≤ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ D by linarith)
      (show 1 ≤ τ - 2 * δ by linarith)
  have hX : 2 * P ≤ (D : ℝ) ^ τ := by
    have h₈ : (D : ℝ) ^ τ = P * (D : ℝ) ^ (2 * δ) := by
      rw [hP, ← Real.rpow_add hD₀, sub_add_cancel]
    rw [h₈, mul_comm]
    exact mul_le_mul_of_nonneg_left h₅ (by linarith)
  have hL₁ : (L D : ℝ) ≤ (D : ℝ) ^ τ := Nat.floor_le (by positivity)
  have hL₂ : (D : ℝ) ^ τ < L D + 1 := Nat.lt_floor_add_one _
  have hL₃ : P ≤ L D := by linarith
  have hDL : D < L D := by
    have : (D : ℝ) < L D := by linarith
    exact_mod_cast this
  refine ⟨D, by omega, hDL, ?_, ?_⟩
  · have h₄ : 1 + spikeConst σ ≤ Real.log (L D) := h₄
    have hκ := spikeConst_nonneg hσ₁
    set x := Real.log (L D) with hx
    have hx₁ : 1 ≤ x := by linarith
    have h₈ : longPart J D (L D) ≤ x ^ c + spikeConst σ := by
      have h₉ := longPart_add (summable_onSet hJ Sᶜ) (summable_onSet hJ S) D (L D)
      rw [onSet_add] at h₉
      rw [h₉]
      exact add_le_add ((longPart_le_crossing (summable_onSet hJ _) (by omega) _).trans h₃)
        (h.longPart_le h₆ hDS hL₁)
    refine h₈.trans ?_
    have h₉ : 1 ≤ x ^ c := Real.one_le_rpow hx₁ hc₀
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    have h₁₀ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ x ^ c by linarith)
    have h₁₁ := mul_le_mul_of_nonneg_right h₉ hκ
    linarith
  · have h₈ : crossing J D ^ 3 ≤ ((D : ℝ) ^ (σ + δ)) ^ 3 :=
      pow_le_pow_left₀ (crossing_nonneg _ _) h₁ 3
    refine le_trans ?_ hL₃
    calc (D : ℝ) * crossing J D ^ 3 * Real.exp (Real.log (L D) ^ (1 / 2 : ℝ))
        ≤ D * ((D : ℝ) ^ (σ + δ)) ^ 3 * (D : ℝ) ^ δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₈ hD₀.le) (h₂ _ (by omega) hL₁)
            (Real.exp_pos _).le (by positivity)
      _ = P := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD₀.le, hP]
          nth_rw 1 [← Real.rpow_one (D : ℝ)]
          rw [← Real.rpow_add hD₀, ← Real.rpow_add hD₀]
          congr 1
          rw [hτδ]
          push_cast
          ring

/-- Sparse spikes and polylogarithmic couplings are summable. -/
theorem summable_of_sparse {C : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (hsparse : ∀ m ∈ S, ∀ n ∈ S, m < n → (m : ℝ) ^ (1 + a) ≤ n)
    (hspike : ∀ᶠ d : ℕ in atTop, d ∈ S → (J d : ℝ) ≤ (d : ℝ) ^ (-1 + σ))
    (hbulk : ∀ᶠ d : ℕ in atTop, d ∉ S → (d : ℝ) ^ 2 * J d ≤ Real.log d ^ C) : Summable J := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hspike
  obtain ⟨n₂, hn₂, hn₃⟩ := (((tendsto_natCast_rpow ha).eventually_ge_atTop 2).and
    (eventually_ge_atTop (max n₁ 1))).exists
  have h : Spiky J S a σ n₂ := ⟨ha, hσ, (le_max_right _ _).trans hn₃, hn₂, hsparse,
    fun d hd ↦ hn₁ d (((le_max_left _ _).trans hn₃).trans hd)⟩
  have h₁ : Summable (onSet Sᶜ J) := by
    rw [← NNReal.summable_coe]
    refine .of_norm_bounded_eventually_nat (g := fun d : ℕ ↦ (d : ℝ) ^ (-(3 / 2) : ℝ))
      (Real.summable_nat_rpow.mpr (by norm_num)) ?_
    filter_upwards [hbulk, eventually_log_rpow_le C (show (0 : ℝ) < 1 / 2 by norm_num) one_pos,
      eventually_gt_atTop 0] with d h₁ h₂ h₃
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr h₃
    by_cases h₄ : d ∈ S
    · rw [onSet, ite_eq_right (Set.notMem_compl_iff.mpr h₄), NNReal.coe_zero]
      positivity
    · rw [onSet, ite_eq_left (Set.mem_compl h₄)]
      refine le_of_mul_le_mul_left ?_ (show 0 < (d : ℝ) ^ 2 by positivity)
      refine ((h₁ h₄).trans h₂).trans_eq ?_
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_add hd₀]
      norm_num
  have h₂ := h₁.add h.summable
  rwa [show (fun d ↦ onSet Sᶜ J d + onSet S J d) = J from onSet_add S J] at h₂

end Travel

variable {J : ℕ → ℝ≥0}

/-! ### Polylogarithmic couplings except at sparse distances -/

/-- `d² J d ≤ (log d)^C` for all large `d` outside a set `S` of distances. If `m < n` are in `S`,
then `n ≥ m^(1 + a)`, and `J d ≤ d^(-1 + o(1))` on `S`. The set may be finite or empty. -/
structure SparseSpikes (J : ℕ → ℝ≥0) (S : Set ℕ) (a C : ℝ) : Prop where
  sparse : ∀ m ∈ S, ∀ n ∈ S, m < n → (m : ℝ) ^ (1 + a) ≤ n
  spike : ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop, d ∈ S → (J d : ℝ) ≤ (d : ℝ) ^ (-1 + η)
  bulk : ∀ᶠ d : ℕ in atTop, d ∉ S → (d : ℝ) ^ 2 * J d ≤ Real.log d ^ C

set_option linter.unusedVariables false in
/-- Couplings with sparse spikes satisfy the hypothesis of the criterion. -/
theorem goodStretches_of_sparseSpikes (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {S : Set ℕ} {a C : ℝ}
    (ha : 0 < a) (h : SparseSpikes J S a C) : ∃ C' ε : ℝ, 0 < ε ∧ GoodStretches J C' ε := by
  have hσ : 0 < a / (2 * (4 + a)) := by positivity
  refine Travel.goodStretches_of_sparse hJ ha hσ ?_ h.sparse (h.spike _ hσ) h.bulk
  have h₁ : a / (2 * (4 + a)) * (4 + a) = a / 2 := by field_simp
  linarith

/-- **No infinite cluster at the critical point.** -/
theorem theta_critical_eq_zero_of_sparseSpikes (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {S : Set ℕ} {a C : ℝ}
    (ha : 0 < a) (h : SparseSpikes J S a C) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  obtain ⟨C', ε, hε, h'⟩ := goodStretches_of_sparseSpikes hJ hheavy ha h
  exact theta_critical_eq_zero_of_goodStretches hJ hheavy hε h'

/-- The density is continuous at the critical point. -/
theorem continuousAt_theta_critical_of_sparseSpikes (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {S : Set ℕ} {a C : ℝ}
    (ha : 0 < a) (h : SparseSpikes J S a C) :
    ContinuousAt (kernel J hJ).theta (kernel J hJ).critical := by
  obtain ⟨C', ε, hε, h'⟩ := goodStretches_of_sparseSpikes hJ hheavy ha h
  exact continuousAt_theta_critical_of_goodStretches hJ hheavy hε h'

end StatMech.Excess
