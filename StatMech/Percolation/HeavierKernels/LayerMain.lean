module

public import StatMech.Percolation.CriticalDensity.RightContinuity
public import StatMech.Percolation.HeavierKernels.LayerBlocks
public import StatMech.Percolation.HeavierKernels.LayerDeletion
public import StatMech.Percolation.LongRange.Subcritical

/-!
# No percolation at the critical point of a heavy kernel

Let `J` be summable with `d² J d → ∞`.

* `critical_pos_of_heavy`: the critical point is positive and percolation occurs.
* `denseBlocks_of_level`: if the large couplings satisfy the counting condition and percolation
  occurs at `β`, then at arbitrarily large lengths an interval has an internal cluster of positive
  density with positive probability.
* `theta_critical_eq_zero_of_level`: hence there is no percolation at the critical point.
* `continuousAt_theta_critical`: then the density of the infinite cluster is continuous there.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

open RightContinuity LayerLevel LayerDeletion

variable {J : ℕ → ℝ≥0}

/-- For `d² J d → ∞` the critical point is positive and percolation occurs. -/
theorem critical_pos_of_heavy (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) :
    0 < (kernel J hJ).critical ∧ ∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β := by
  -- Compare with the kernel cut down to the inverse square.
  let J' : ℕ → ℝ≥0 := fun d ↦ min (J d) (((d : ℝ≥0) ^ 2)⁻¹)
  have hle : J' ≤ J := fun d ↦ min_le_left _ _
  have hJ' : Summable J' := NNReal.summable_of_le hle hJ
  have hlarge : ∀ᶠ d : ℕ in atTop, 1 ≤ (d : ℝ) ^ 2 * J d ∧ 0 < d :=
    (hheavy.eventually_ge_atTop 1).and (eventually_gt_atTop 0)
  have hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J' d) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlarge] with d ⟨hd, hd0⟩
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have h : ((d : ℝ≥0) ^ 2)⁻¹ ≤ J d := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
      exact hd
    simp only [J', min_eq_right h]
    push_cast
    field_simp
  obtain ⟨β, hβ, hpos⟩ := exists_theta_pos hJ' one_pos hlim
  have hθ : 0 < (kernel J hJ).theta β := by
    lift β to ℝ≥0 using hβ
    rw [← theta_smul] at hpos ⊢
    exact hpos.trans_le (theta_mono_rates fun d ↦ mul_le_mul_right (hle d) β)
  refine ⟨(kernel J hJ).critical_pos ⟨β, hβ, hθ⟩ ?_, β, hβ, hθ⟩
  obtain ⟨d, hd, -⟩ := hlarge.exists
  refine (kernel J hJ).summable.tsum_pos (kernel J hJ).nonneg (fun _ ↦ (d : ℤ)) ?_
  change (0 : ℝ) < J ((d : ℤ).natAbs)
  rw [Int.natAbs_natCast]
  by_contra h0
  have h1 : (J d : ℝ) = 0 := le_antisymm (not_lt.mp h0) (NNReal.coe_nonneg _)
  rw [h1, mul_zero] at hd
  linarith

namespace LayerMain

/-- One scale. Let the deficit grow little between `N / 2` and `N`, compared with `N²` times the
`⌈ε N⌉`-th largest rate, and let the layer be so small that its deletion lowers the density at the
rate `θ²`. Then some internal cluster of an interval of length `N` has at least `θ² ε / 8 · N`
points with probability at least `θ² ε / 8`. -/
theorem le_prob_large_cluster (hJ : Summable J) {β : ℝ≥0} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) {M N : ℕ} (hN : 0 < N) (hMN : (N : ℝ) = 2 * M) (hb : 0 < level J ε N)
    (hdef : deficit (β • J) N - deficit (β • J) M ≤
      theta (β • J) ^ 2 / 8 * β * ε * (N ^ 2 * level J ε N))
    (hresp : (theta (β • J) ^ 2 - theta (β • J) ^ 2 / 4) *
      ∑' d, (layer J β ε N (d + 1) : ℝ) ≤
        density (β • J) - density (β • J - layer J β ε N)) :
    theta (β • J) ^ 2 * ε / 8 ≤ (lineLaw (β • J)).real
      {ω | ∃ x : Fin N, theta (β • J) ^ 2 * ε / 8 * N ≤ #(internalCluster N ω x)} := by
  set K := β • J
  set θ := theta K
  set η := θ ^ 2 * ε / 8 with hη
  set b := level J ε N
  set P := (lineLaw K).real {ω | ∃ x : Fin N, η * N ≤ #(internalCluster N ω x)}
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.mpr hb
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hMN' : M ≤ N := by
    have : (M : ℝ) ≤ N := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  have hK : Summable K := hJ.const_smul β
  have h₁ := sub_le_sum_linkProb hK (layer_le (J := J) (ε := ε) (N := N) β) hMN'
  have h₂ : ∑ e : IntervalEdge N, (layer J β ε N (separation e) : ℝ) *
      linkProb (interval N) (rate K N) e.1.1 e.1.2 ≤ β * b * (η * N ^ 2 + N ^ 2 * P) := by
    refine (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (layer_le_level β (separation e)))
      (linkProb_mem_Icc _ _ _ _).1).trans ?_
    rw [← mul_sum, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (sum_linkProb_le K N (by positivity)) (by positivity)
  have h₃ := (tsum_layer_mem_Icc (J := J) β hε hε' hN).1
  have h₄ : (θ ^ 2 - θ ^ 2 / 4) * (ε * N * (β * b)) ≤
      density K - density (K - layer J β ε N) :=
    (mul_le_mul_of_nonneg_left h₃ (by nlinarith [sq_nonneg θ])).trans hresp
  have h₅ : (N : ℝ) - M = N / 2 := by linarith
  rw [h₅] at h₁
  have h₆ := mul_le_mul_of_nonneg_left h₄ (by positivity : (0 : ℝ) ≤ N / 2)
  have h₇ : (β * b * N ^ 2 : ℝ) * (2 * η) ≤ (β * b * N ^ 2) * (η + P) := by
    have h₈ : (β * b * N ^ 2 : ℝ) * (2 * η) = N / 2 * ((θ ^ 2 - θ ^ 2 / 4) * (ε * N * (β * b))) -
        θ ^ 2 / 8 * β * ε * (N ^ 2 * b) := by
      rw [hη]
      ring
    have h₉ : (β * b * N ^ 2 : ℝ) * (η + P) = β * b * (η * N ^ 2 + N ^ 2 * P) := by ring
    rw [h₈, h₉]
    linarith
  have := le_of_mul_le_mul_left h₇ (by positivity)
  linarith

end LayerMain

open LayerMain

/-- If the large couplings satisfy the counting condition and percolation occurs at `β`, then `β J`
has dense blocks. -/
theorem denseBlocks_of_level (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {β : ℝ≥0} (hβ : 0 < β)
    (hθ : 0 < theta (β • J)) (h : LevelCondition J) : DenseBlocks (β • J) := by
  have hK : Summable (β • J) := hJ.const_smul β
  set θ := theta (β • J)
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨ε, hε, hε', hfreq⟩ := h (θ ^ 2 / 16) (by positivity)
  obtain ⟨δ₀, hδ₀, hresp⟩ := deletion_response hK (show 0 < θ ^ 2 / 4 by positivity)
  have hpow : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  let g : ℕ → ℝ := fun k ↦ 4 ^ k * (level J ε (2 ^ k) : ℝ)
  have hsq (k : ℕ) : (((2 ^ k : ℕ) : ℝ)) ^ 2 = 4 ^ k := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hg : Tendsto g atTop atTop :=
    ((tendsto_sq_mul_level hheavy hε hε').comp hpow).congr fun k ↦ by
      simp only [Function.comp_apply, hsq, g]
  have hsmall : Tendsto (fun k : ℕ ↦ (β : ℝ) * (((2 ^ k : ℕ) : ℝ) * level J ε (2 ^ k))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_mul_level hJ hε hε'.le).comp hpow).const_mul (β : ℝ)
  have hcross (k : ℕ) : deficit (β • J) (2 ^ k) ≤ β * crossing J (2 ^ k) := by
    refine (deficit_le hK _).trans_eq ?_
    rw [crossing, ← _root_.tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hstep := frequently_step_le (c := fun k ↦ deficit (β • J) (2 ^ k)) (g := g)
    (κ := θ ^ 2 / 8 * β * ε) (by positivity) (fun k ↦ deficit_nonneg hK _)
    (fun k ↦ by positivity) hg (hfreq.mono fun k hk ↦ by
      refine (hcross k).trans ((mul_le_mul_of_nonneg_left hk hβ'.le).trans_eq ?_)
      ring)
  have hnext := tendsto_add_atTop_nat 1
  have hev := (hnext.eventually (hsmall.eventually_le_const hδ₀)).and
    (hnext.eventually (hg.eventually_gt_atTop 0))
  refine ⟨θ ^ 2 * ε / 8, by positivity, (hpow.comp hnext).frequently
    ((hstep.and_eventually hev).mono fun k ⟨hk, hk₁, hk₂⟩ ↦ ?_)⟩
  have hb : 0 < level J ε (2 ^ (k + 1)) :=
    NNReal.coe_pos.mp (pos_of_mul_pos_right hk₂ (by positivity))
  exact le_prob_large_cluster hJ hβ hε hε'.le (M := 2 ^ k) (N := 2 ^ (k + 1)) (by positivity)
    (by push_cast; ring) hb (by rw [hsq]; exact hk) (hresp _ (layer_le β)
      ((tsum_layer_mem_Icc β hε hε'.le (by positivity)).2.trans hk₁))

/-- **Proportion condition.** Let `J` be summable with `d² J d → ∞`. If
`inf_ε liminf_k Φ(2^k) / (ε ∑_{j ≤ k} 4^j b_j(ε)) = 0`, where `0 < ε < 1` and `b_j(ε)` is the
`⌈ε 2^j⌉`-th largest of `J 1, …, J (2^j)`, then there is no percolation at the critical point. -/
theorem theta_critical_eq_zero_of_level (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ᶠ k in atTop,
      crossing J (2 ^ k) ≤ δ * (ε * ∑ j ∈ range (k + 1), 4 ^ j * (level J ε (2 ^ j) : ℝ))) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  by_contra hne
  have hc := (critical_pos_of_heavy hJ hheavy).1
  have hθ : 0 < theta ((kernel J hJ).critical.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal _ hc.le]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨β, hβ, hlt, hpos⟩ := exists_lt_theta_pos hJ hheavy hc
    (denseBlocks_of_level hJ hheavy (Real.toNNReal_pos.mpr hc) hθ h)
  exact absurd ((kernel J hJ).critical_le hβ hpos) hlt.not_ge

/-- If there is no percolation at the critical point, then the density is continuous there. -/
theorem continuousAt_theta_critical (hJ : Summable J) (hc : 0 < (kernel J hJ).critical)
    (h : (kernel J hJ).theta (kernel J hJ).critical = 0) :
    ContinuousAt (kernel J hJ).theta (kernel J hJ).critical := by
  refine continuousAt_iff_continuous_left'_right'.mpr
    ⟨?_, (continuousWithinAt_theta hJ hc.le).mono Set.Ioi_subset_Ici_self⟩
  have h0 : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio (kernel J hJ).critical)
    (kernel J hJ).critical := continuousWithinAt_const
  refine h0.congr_of_eventuallyEq ?_ h
  filter_upwards [Ioo_mem_nhdsLT hc] with β hβ
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) measureReal_nonneg
  exact absurd ((kernel J hJ).critical_le hβ.1.le hpos) hβ.2.not_ge

end StatMech.Excess
