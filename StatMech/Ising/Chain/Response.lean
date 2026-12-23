module

public import StatMech.Ising.Chain.Pressure
public import StatMech.Ising.Chain.ResponseComparison
public import StatMech.Ising.Chain.ResponseFree

/-!
# Response of the pressure to the removal of weak couplings

If the couplings `D k` have small total `ℓ`, then removing them lowers the pressure by at least
`(m² - o(1)) ℓ`, with the spontaneous magnetization `m` before the removal. In a field `a = 2 ℓ` the
magnetization after the removal is still at least `m`. It has to be controlled in weaker fields as
well. There the Lee–Yang theorem expresses it, up to a small error, by its values in stronger
fields.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.IsingChain.ResponseApprox (factor exists_approx)
open StatMech.IsingChain.ResponseFree
namespace StatMech.IsingChain

variable {K : ℕ → ℝ≥0}

namespace Response

/-- In a positive field the mean spin per site of a free interval converges to the
magnetization. -/
theorem tendsto_freeMean (hK : Summable K) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun N ↦ freeMean K N h) atTop (𝓝 (magnetization K h)) := by
  have hp {y : ℝ} (hy : h < y) := (tendsto_pressure hK (hh.trans hy).le).sub
    (tendsto_pressure hK hh.le)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h₁ : Tendsto (fun y ↦ a * Real.tanh y) (𝓝[>] h) (𝓝 (a * Real.tanh h)) :=
      ((continuous_tanh.tendsto h).const_mul a).mono_left nhdsWithin_le_nhds
    obtain ⟨y, h₂, hy⟩ := ((h₁.eventually_lt_const
      (mul_lt_mul_of_pos_right ha (tanh_pos hh))).and self_mem_nhdsWithin).exists
    have hy₀ : 0 < y - h := sub_pos.2 hy
    have hy₁ := tanh_pos (hh.trans hy)
    have h₃ : (y - h) * (a * Real.tanh y) < (pressure K y - pressure K h) * Real.tanh h := by
      refine (mul_lt_mul_of_pos_left h₂ hy₀).trans_le ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Pressure.slope_ge hK hh.le (le_of_lt hy)) (tanh_pos hh).le
    filter_upwards [((hp hy).mul_const (Real.tanh h)).eventually_const_lt h₃] with N hN
    have h₄ := mul_le_mul_of_nonneg_right (sub_mul_freeMean_le K N y h) (tanh_pos hh).le
    have h₅ := mul_le_mul_of_nonneg_left (freeMean_mul_tanh_le K N hh (le_of_lt hy)) hy₀.le
    have h₆ : (y - h) * (a * Real.tanh y) < (y - h) * (Real.tanh y * freeMean K N h) := by linarith
    rw [mul_comm a] at h₆
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h₆ hy₀.le) hy₁.le
  · have h₁ := (continuousWithinAt_magnetization hK hh.le).mono_left
      (nhdsWithin_mono h Set.Ioi_subset_Ici_self)
    obtain ⟨y, h₂, hy⟩ := ((h₁.eventually_lt_const hb).and self_mem_nhdsWithin).exists
    have hy₀ : 0 < y - h := sub_pos.2 hy
    have h₃ : pressure K y - pressure K h < (y - h) * b :=
      (Pressure.slope_le hK hh.le (le_of_lt hy)).trans_lt (mul_lt_mul_of_pos_left h₂ hy₀)
    filter_upwards [(hp hy).eventually_lt_const h₃] with N hN
    exact lt_of_mul_lt_mul_left ((sub_mul_freeMean_le K N h y).trans_lt hN) hy₀.le

/-- An approximation by the factors carries over to the magnetization, uniformly in the
couplings. -/
theorem abs_magnetization_sub_le (hK : Summable K) {t ε T : ℝ} {s : Finset ℝ} {u c : ℝ → ℝ}
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, |factor t w - ∑ x ∈ s, c x * factor (u x) w| ≤ ε)
    (ht : 0 < t) (ht' : t < 1) (hT : 0 < T) (hT' : T < 1) (hu : ∀ x, 1 ≤ u x)
    (huT : ∀ x ∈ s, u x * T < 1) :
    |magnetization K (Real.artanh (t * T)) -
      ∑ x ∈ s, c x * magnetization K (Real.artanh (u x * T))| ≤ ε := by
  refine le_of_tendsto' (((tendsto_freeMean hK (Real.artanh_pos ⟨mul_pos ht hT, ?_⟩)).sub
    (tendsto_finsetSum s fun x hx ↦ (tendsto_freeMean hK (Real.artanh_pos
      ⟨mul_pos (one_pos.trans_le (hu x)) hT, huT x hx⟩)).const_mul (c x))).abs) fun N ↦
        abs_freeMean_sub_le K N h ht ht' hT hT' (fun x _ ↦ hu x) huT
  exact (mul_lt_of_lt_one_left hT ht').trans hT'

variable {D : ℕ → ℕ → ℝ≥0}

theorem summable_sub (hK : Summable K) (D : ℕ → ℝ≥0) : Summable (K - D) :=
  NNReal.summable_of_le (fun _ ↦ tsub_le_self) hK

/-- After the removal of `D k` the magnetization in the field `2 total (D k)` is at least the
spontaneous magnetization before. -/
theorem magnetization_zero_le (hK : Summable K) (hD : ∀ k, D k ≤ K) (k : ℕ) {b : ℝ}
    (hb : 2 * total (D k) ≤ b) : magnetization K 0 ≤ magnetization (K - D k) b := by
  have h₀ : 0 ≤ 2 * total (D k) :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)
  refine (magnetization_le_add hK (hD k) le_rfl).trans ?_
  rw [zero_add]
  exact magnetization_monotoneOn (summable_sub hK _) h₀ (h₀.trans hb) hb

/-- The magnetization after the removal of `D k` is asymptotically at least the spontaneous
magnetization before, also in the weaker field whose hyperbolic tangent is `t < 1` times the one of
`2 total (D k)`. -/
theorem eventually_lt_magnetization (hK : Summable K) (hD : ∀ k, D k ≤ K)
    (hpos : ∀ k, 0 < total (D k)) (hlim : Tendsto (fun k ↦ total (D k)) atTop (𝓝 0)) {t a : ℝ}
    (ht : 0 < t) (ht' : t < 1) (ha : a < magnetization K 0) : ∀ᶠ k in atTop,
      a < magnetization (K - D k) (Real.artanh (t * Real.tanh (2 * total (D k)))) := by
  set m := magnetization K 0
  set T : ℕ → ℝ := fun k ↦ Real.tanh (2 * total (D k))
  have hT₀ (k : ℕ) : 0 < T k := tanh_pos (mul_pos two_pos (hpos k))
  have hT₁ (k : ℕ) : T k < 1 := Real.tanh_lt_one _
  have hTlim : Tendsto T atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_tanh.tendsto _).comp (hlim.const_mul 2)
  obtain ⟨s, u, c, hu, h⟩ := exists_approx ht (ε := (m - a) / 3) (by linarith)
  have hulim (x : ℝ) : Tendsto (fun k ↦ u x * T k) atTop (𝓝 0) := by
    simpa using hTlim.const_mul (u x)
  have hu₀ (x : ℝ) (k : ℕ) : 0 ≤ u x * T k := (mul_pos (one_pos.trans_le (hu x)) (hT₀ k)).le
  have hM (x : ℝ) : Tendsto (fun k ↦ magnetization K (Real.artanh (u x * T k))) atTop (𝓝 m) := by
    refine (continuousWithinAt_magnetization hK le_rfl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ Real.artanh_nonneg (hu₀ x k)⟩)
    simpa [Function.comp_def] using continuousAt_artanh_zero.tendsto.comp (hulim x)
  have hR : Tendsto (fun k ↦ ∑ x ∈ s, |c x| * (magnetization K (Real.artanh (u x * T k)) - m))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s fun x _ ↦ ((hM x).sub_const m).const_mul |c x|
  filter_upwards [hR.eventually_lt_const (show 0 < (m - a) / 3 by linarith),
    (eventually_all_finset s).2 fun x _ ↦ (hulim x).eventually_lt_const one_pos] with k hk huT
  have h₁ := abs_magnetization_sub_le hK h ht ht' (hT₀ k) (hT₁ k) hu huT
  have h₂ := abs_magnetization_sub_le (summable_sub hK (D k)) h ht ht' (hT₀ k) (hT₁ k) hu huT
  have h₃ : |∑ x ∈ s, c x * magnetization K (Real.artanh (u x * T k)) -
      ∑ x ∈ s, c x * magnetization (K - D k) (Real.artanh (u x * T k))| ≤
        ∑ x ∈ s, |c x| * (magnetization K (Real.artanh (u x * T k)) - m) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h₄ := magnetization_mono (D := K - D k) hK (fun _ ↦ tsub_le_self)
      (Real.artanh_nonneg (hu₀ x k))
    have h₅ : 2 * total (D k) ≤ Real.artanh (u x * T k) := by
      rw [← Real.artanh_tanh (2 * total (D k))]
      exact Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (huT x hx)
        (le_mul_of_one_le_left (hT₀ k).le (hu x))
    have h₆ := magnetization_zero_le hK hD k h₅
    rw [abs_of_nonneg (sub_nonneg.2 h₄)]
    linarith
  have h₄ : m ≤ magnetization K (Real.artanh (t * T k)) :=
    magnetization_monotoneOn hK Set.self_mem_Ici
      (Real.artanh_nonneg (mul_pos ht (hT₀ k)).le) (Real.artanh_nonneg (mul_pos ht (hT₀ k)).le)
  linarith [(abs_le.1 h₁).2, (abs_le.1 h₂).1, (abs_le.1 h₃).2]

end Response

open Response

/-- **Response.** Removing couplings of small total `ℓ` lowers the pressure by at least
`(m² - o(1)) ℓ`, with the spontaneous magnetization `m` before the removal. -/
theorem eventually_response (hK : Summable K) {D : ℕ → ℕ → ℝ≥0} (hD : ∀ k, D k ≤ K)
    (hpos : ∀ k, 0 < total (D k)) (hlim : Tendsto (fun k ↦ total (D k)) atTop (𝓝 0)) {c : ℝ}
    (hc : c < magnetization K 0 ^ 2) :
    ∀ᶠ k in atTop, c * total (D k) ≤ pressure K 0 - pressure (K - D k) 0 := by
  set m := magnetization K 0
  have hm₀ : 0 ≤ m := (magnetization_mem hK le_rfl).1
  obtain ⟨t, ht, ht₁, ht₂⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ t ≤ (m ^ 2 - c) / 24 :=
    ⟨min (1 / 4) ((m ^ 2 - c) / 24), lt_min (by norm_num) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hlim₂ : Tendsto (fun k ↦ 2 * total (D k)) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  have h₁ : Tendsto (fun k ↦ magnetization K (2 * total (D k))) atTop (𝓝 m) :=
    (continuousWithinAt_magnetization hK le_rfl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim₂, .of_forall fun k ↦ (mul_pos two_pos (hpos k)).le⟩)
  filter_upwards [h₁.eventually_lt_const (show m < m + (m ^ 2 - c) / 12 by linarith),
    eventually_lt_magnetization hK hD hpos hlim ht (by linarith)
      (show m - (m ^ 2 - c) / 12 < m by linarith)] with k h₂ h₃
  have hk := hpos k
  set ℓ := total (D k)
  set b := Real.artanh (t * Real.tanh (2 * ℓ))
  have hs := summable_sub hK (D k)
  have hℓ : 0 ≤ 2 * ℓ := by positivity
  have hb₀ : 0 ≤ b := Real.artanh_nonneg (mul_nonneg ht.le (tanh_pos (by positivity)).le)
  have hb₁ : b ≤ 4 * t * (2 * ℓ) := artanh_mul_tanh_le ht.le (by linarith) hℓ
  have hb₂ : b ≤ 2 * ℓ := hb₁.trans (mul_le_of_le_one_left hℓ (by linarith))
  have h₄ := total_mul_sq_le hK (hD k) hℓ
  have h₅ : m ^ 2 ≤ magnetization (K - D k) (2 * ℓ) ^ 2 :=
    pow_le_pow_left₀ hm₀ (magnetization_zero_le hK hD k le_rfl) 2
  have h₆ := Pressure.slope_le hK le_rfl hℓ
  have h₇ := Pressure.slope_ge hs hb₀ hb₂
  have h₈ := (mul_nonneg (sub_nonneg.2 hb₀) (magnetization_mem hs le_rfl).1).trans
    (Pressure.slope_ge hs le_rfl hb₀)
  have h₉ := mul_le_of_le_one_right hb₀ (magnetization_mem hs hb₀).2
  have h₁₀ := mul_le_mul_of_nonneg_left h₅ hk.le
  have h₁₁ := mul_le_mul_of_nonneg_left (h₂.le.trans (show _ ≤ magnetization (K - D k) b +
    (m ^ 2 - c) / 6 by linarith)) hℓ
  have h₁₂ := mul_le_mul_of_nonneg_left ht₂ hk.le
  linarith

end StatMech.IsingChain
