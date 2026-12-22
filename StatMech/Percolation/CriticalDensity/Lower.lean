module

public import StatMech.Percolation.CriticalDensity.LowerExit
public import StatMech.Percolation.CriticalDensity.RightContinuity
public import StatMech.Percolation.CriticalDensity.Threshold

/-!
# The lower bound for the density of the infinite cluster

If a summable kernel on the line satisfies `lim sup d² K d ≤ β` and percolation occurs, then
`β θ² ≥ 1`. This is a known result of Aizenman and Newman, *Discontinuity of the percolation density
in one dimensional `1 / |x - y|²` percolation models* (1986). The proof follows Duminil-Copin,
Garban and Tassion, arXiv:2011.04642, who write it for `K d = β / d²`.

If `β θ² < 1`, a block of `6 n` points fails to be crossed by pairs of length at most `n` with
probability bounded below along a sequence of scales, because most blocks inside a longer block have
neither a bridge over them nor a long open pair near them. Then an interval of any length is left by
no path with probability bounded below. This contradicts the existence of an infinite cluster.

The bound extends to the critical point by right-continuity of the density. So the density jumps
there.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K J : ℕ → ℝ≥0}

namespace Lower

/-- For large `C` the number of blocks makes up for the probability that a block is bridged. -/
theorem exists_large {κ b : ℝ} (hκ : κ < 1) : ∃ C₀ : ℕ, 9 ≤ C₀ ∧ ∀ C ≥ C₀,
    2 ≤ ((C / 9 : ℕ) : ℝ) * Real.exp (-(κ * Real.log C + 20 * b)) := by
  have ht : Tendsto (fun C : ℕ ↦ (1 - κ) * Real.log C) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr hκ)
  obtain ⟨C₁, hC₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (Real.log 36 + 20 * b))
  refine ⟨max C₁ 9, le_max_right _ _, fun C hC ↦ ?_⟩
  have h₁ := hC₁ C ((le_max_left _ _).trans hC)
  have h₂ : 9 ≤ C := (le_max_right _ _).trans hC
  have hC₀ : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have h₃ : (C : ℝ) / 18 ≤ (C / 9 : ℕ) := by
    have : C ≤ 18 * (C / 9) := by omega
    have : (C : ℝ) ≤ 18 * (C / 9 : ℕ) := by exact_mod_cast this
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)
  have h₄ : (36 : ℝ) ≤ C * Real.exp (-(κ * Real.log C + 20 * b)) := by
    nth_rw 1 [← Real.exp_log hC₀]
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (by norm_num)]
    linarith
  linarith

/-- A lower bound `t ≤ 1 / C` for the probability that a block is not crossed passes from scale `n`
to scale `C n`, for all large `n` and `C`. -/
theorem exists_step (hK : Summable K) {b ρ₁ ρ ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (hθ : theta K < ρ₁) (hρ : ρ₁ < ρ) (hκ : (1 + ε) * b * ρ ^ 2 < 1)
    (hlim : ∀ᶠ d : ℕ in atTop, (K d : ℝ) ≤ b / (d : ℝ) ^ 2) :
    ∃ n₀ C₀ : ℕ, 1 ≤ n₀ ∧ 2 ≤ C₀ ∧ (∀ d > n₀, (K d : ℝ) ≤ b / (d : ℝ) ^ 2) ∧
      ∀ n ≥ n₀, ∀ C ≥ C₀, ∀ t : ℝ, 0 ≤ t → t * C ≤ 1 →
        t ≤ 1 - (lawZ K).real (Crossed n 0) → t ≤ 1 - (lawZ K).real (Crossed (C * n) 0) := by
  have hρ₀ : 0 < ρ₁ := (theta_nonneg K).trans_lt hθ
  have hK₀ : Tendsto (fun d ↦ (K d : ℝ)) atTop (𝓝 0) :=
    (NNReal.summable_coe.mpr hK).tendsto_atTop_zero
  obtain ⟨R, hR⟩ := exists_esc_lt hθ
  set η := (ρ ^ 2 - ρ₁ ^ 2) / (2 * R + 1) ^ 2
  have hη : 0 < η := div_pos (by nlinarith) (by positivity)
  have hη' : ρ₁ ^ 2 + (2 * R + 1) ^ 2 * η = ρ ^ 2 := by
    simp only [η]
    field_simp
    ring
  have hq : 0 < ε / ((1 + ε) * (ρ ^ 2 + 1)) := by positivity
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((hK₀.eventually_le_const hη).and ((hK₀.eventually_le_const hq).and hlim))
  obtain ⟨C₀, hC₀, hC⟩ := exists_large (κ := (1 + ε) * b * ρ ^ 2) (b := b) hκ
  refine ⟨D + R + 1, C₀, by omega, by omega, fun d hd ↦ (hD d (by omega)).2.2,
    fun n hn C hCC t ht htC htn ↦ ?_⟩
  have hdec (d : ℕ) (hd : d > n) : (K d : ℝ) ≤ b / (d : ℝ) ^ 2 := (hD d (by omega)).2.2
  have hU (c : ℤ) := unbridged_ge (K := K) (R := R) (q := ρ ^ 2) (κ := (1 + ε) * b * ρ ^ 2) (C := C)
    (n := n) hb (by positivity) (by omega) (by omega) hdec (fun u v huv ↦ by
      rw [← hη']
      exact bridge_le (D := D + 1) hR (fun d hd ↦ (hD d (by omega)).1) (by omega) (by omega))
    (fun d hd ↦ by
      have h₁ := (hD d (by omega)).2.1
      have h₂ : (1 + ε) * (K d * ρ ^ 2) ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at h₁
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + ε) (NNReal.coe_nonneg (K d))]
      refine le_trans ?_ (exp_le_one_sub hε (by positivity) h₂)
      rw [Real.exp_le_exp, neg_le_neg_iff]
      calc (1 + ε) * (K d * ρ ^ 2) ≤ (1 + ε) * (b / (d : ℝ) ^ 2 * ρ ^ 2) := by
            gcongr
            exact hdec d hd
        _ = _ := by ring) c
  refine le_trans ?_ (not_crossed_ge (by omega) (by omega) hU ht htn htC)
  have := mul_le_mul_of_nonneg_left (hC C hCC) ht
  linarith

/-- The lower bound, with room to spare in all constants. -/
theorem not_theta_pos (hK : Summable K) {b ρ₁ ρ ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (hθ : theta K < ρ₁) (hρ : ρ₁ < ρ) (hκ : (1 + ε) * b * ρ ^ 2 < 1)
    (hlim : ∀ᶠ d : ℕ in atTop, (K d : ℝ) ≤ b / (d : ℝ) ^ 2) : ¬ 0 < theta K := by
  intro hpos
  obtain ⟨n₀, C₀, hn₀, hC₀, hdec, hstep⟩ := exists_step hK hb hε hθ hρ hκ hlim
  obtain ⟨C, hCC, hC⟩ : ∃ C ≥ C₀, 1 / (C : ℝ) ≤ 1 - (lawZ K).real (Crossed n₀ 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
      (not_crossed_pos K n₀ 0)
    obtain ⟨C, h₁, h₂⟩ := (h.and (eventually_ge_atTop C₀)).exists
    exact ⟨C, h₂, h₁⟩
  have hC₁ : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hscale (k : ℕ) : n₀ ≤ C ^ k * n₀ := Nat.le_mul_of_pos_left _ (pow_pos (by omega) k)
  have hp (k : ℕ) : 1 / (C : ℝ) ≤ 1 - (lawZ K).real (Crossed (C ^ k * n₀) 0) := by
    induction k with
    | zero => simpa using hC
    | succ k ih =>
      have := hstep _ (hscale k) C hCC _ (by positivity) (by field_simp; rfl) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  set δ := Real.exp (-(36 * b)) * (1 / (C : ℝ) * (1 / C))
  have hδ : 0 < δ := by positivity
  have hle (k : ℕ) : (lawZ K).real (Meets k) ≤ 1 - δ := by
    have hk : k ≤ C ^ k * n₀ := (Nat.lt_pow_self (by omega)).le.trans
      (Nat.le_mul_of_pos_right _ (by omega))
    refine (measureReal_mono (meets_mono hk)).trans (real_meets_le fun M ↦ ?_)
    exact real_out_le hb (hn₀.trans (hscale k))
      (fun d hd ↦ hdec d ((hscale k).trans_lt hd)) (by positivity) (hp k) M
  have := le_of_tendsto' (tendsto_meets hpos) hle
  linarith

end Lower

/-- **Lower bound for the density.** Let `K` be summable with `lim sup d² K d ≤ β`. If percolation
on `ℤ` with probabilities `1 - exp (-K |x - y|)` has an infinite cluster, then its density satisfies
`β θ_K² ≥ 1`. -/
theorem one_le_mul_theta_sq (hK : Summable K) {β : ℝ}
    (hlim : ∀ β' > β, ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 * K d ≤ β') (hθ : 0 < theta K) :
    1 ≤ β * theta K ^ 2 := by
  by_contra! hlt
  have hc : Continuous fun s : ℝ ↦ (1 + s) * (β + s) * (theta K + s) ^ 2 := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, one_mul] at ht
  obtain ⟨s, h, hs⟩ := ((ht.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  have hd := hlim (β + s) (lt_add_of_pos_right _ hs)
  have hb : 0 ≤ β + s := by
    obtain ⟨d, hd⟩ := hd.exists
    exact le_trans (by positivity) hd
  refine Lower.not_theta_pos hK hb hs (ρ₁ := theta K + s / 2) (ρ := theta K + s) (by linarith)
    (by linarith) h ?_ hθ
  filter_upwards [hd, eventually_gt_atTop 0] with d hd hd₀
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd₀
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hd

/-- **Lower bound at the critical point.** For percolation on `ℤ` with probabilities
`1 - exp (-β J |x - y|)`, `J` summable and `d² J d → B > 0`, the density `θ` of the infinite cluster
at the critical point satisfies `β_c B θ(β_c)² ≥ 1`. -/
theorem one_le_critical_mul_theta_sq (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    1 ≤ (kernel J hJ).critical * B * (kernel J hJ).theta (kernel J hJ).critical ^ 2 := by
  set k := kernel J hJ
  have h₀ : 0 ≤ k.critical := Real.sInf_nonneg fun _ h ↦ h.1
  have hθ {b : ℝ} (hb : 0 ≤ b) : k.theta b = theta (b.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal b hb]
  have habove (β : ℝ) (hβ : k.critical < β) : 1 ≤ β * B * k.theta β ^ 2 := by
    obtain ⟨β₀, ⟨hβ₀, hpos⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := {β : ℝ | 0 ≤ β ∧ 0 < k.theta β}) (exists_theta_pos hJ hB hlim) hβ
    have hβ' : 0 ≤ β := h₀.trans hβ.le
    rw [hθ hβ₀] at hpos
    rw [hθ hβ']
    have ht : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * ((β.toNNReal • J) d : ℝ≥0)) atTop
        (𝓝 (β * B)) := by
      refine (hlim.const_mul β).congr fun d ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal β hβ']
      ring
    exact one_le_mul_theta_sq (hJ.mul_left β.toNNReal)
      (fun β' h ↦ ht.eventually_le_const h) (hpos.trans_le
        (RightContinuity.theta_mono_rates fun d ↦
          mul_le_mul_left (Real.toNNReal_le_toNNReal hlt.le) _))
  have hc : Tendsto (fun β ↦ β * B * k.theta β ^ 2) (𝓝[>] k.critical)
      (𝓝 (k.critical * B * k.theta k.critical ^ 2)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const B).mul
      (((continuousWithinAt_theta hJ h₀).mono Set.Ioi_subset_Ici_self).pow 2)
  exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono habove)

/-- The critical point is positive, and an infinite cluster exists there. So the density jumps from
`0` to a positive value at the critical point. -/
theorem critical_pos_and_theta_pos (hJ : Summable J) {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop (𝓝 B)) :
    0 < (kernel J hJ).critical ∧ 0 < (kernel J hJ).theta (kernel J hJ).critical := by
  have h := one_le_critical_mul_theta_sq hJ hB hlim
  constructor
  · have hc : 0 ≤ (kernel J hJ).critical := Real.sInf_nonneg fun _ h ↦ h.1
    refine hc.lt_of_ne fun h₀ ↦ ?_
    have h₀ : (kernel J hJ).critical = 0 := h₀.symm
    norm_num [h₀] at h
  · refine lt_of_le_of_ne measureReal_nonneg fun h₀ ↦ ?_
    have h₀ : (kernel J hJ).theta (kernel J hJ).critical = 0 := h₀.symm
    norm_num [h₀] at h

end StatMech.Excess
