module

public import StatMech.Percolation.CriticalDensity.CellPairs

/-!
# One good mesh

Deleting a sum of tents over many lengths costs little excess along scales with a running minimum of
the deficit. The cost splits over the lengths, so one of them has a bound that does not depend on
how small the lengths are.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K D : ℕ → ℝ≥0}

/-- The deletion inequality. If deleting `D` lowers the density by at least `(θ² - η) ℓ`, with `ℓ`
the total rate of `D`, and the deficit grows by at most `c` between `m` and `N`, then in an
interval of length `n` between them the pairs weighted by `D` are nearly connected with probability
`θ²`. -/
theorem sum_defect_le (hK : Summable K) (hD : D ≤ K) {m n N : ℕ} (hmn : m ≤ n) (hnN : n ≤ N)
    {c η : ℝ} (hη : 0 ≤ η) (hc : deficit K N - deficit K m ≤ c)
    (hr : (theta K ^ 2 - η) * ∑' d, (D (d + 1) : ℝ) ≤ density K - density (K - D)) :
    ∑ e : IntervalEdge n, (D (separation e) : ℝ) *
        (theta K ^ 2 - linkProb (interval n) (rate K n) e.1.1 e.1.2) ≤
      (theta K ^ 2 * m + η * n) * (∑' d, (D (d + 1) : ℝ)) + c := by
  have hDs : Summable D := NNReal.summable_of_le hD hK
  have hHs : Summable (K - D) := NNReal.summable_of_le (fun d ↦ tsub_le_self) hK
  set l := ∑' d, (D (d + 1) : ℝ)
  have hl : 0 ≤ l := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have h₁ := (intervalExcess_sub_mem_Icc hD n).2
  have h₂ := (intervalExcess_sub_mem_Icc hD m).1
  have h₃ := deficit_monotone hK hnN
  have h₄ := deficit_monotone hHs hmn
  have h₅ : ∑ e : IntervalEdge n, (D (separation e) : ℝ) ≤ n * l := by
    refine (sum_separation (fun d ↦ (D d : ℝ)) n).trans_le ?_
    refine (sum_le_card_nsmul _ _ _ fun i _ ↦ reach_le hDs i).trans_eq ?_
    rw [card_range, nsmul_eq_mul]
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have h₆ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hmn')
  have h₇ := mul_le_mul_of_nonneg_left h₅ (sq_nonneg (theta K))
  have h₈ : 0 ≤ η * m * l := by positivity
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold deficit at h₃ h₄ hc
  change _ ≤ ∑ e : IntervalEdge n, (D (separation e) : ℝ) *
    linkProb (interval n) (rate K n) e.1.1 e.1.2 at h₁
  nlinarith

open CellPairs ScaleChoice

/-- One good mesh. Along scales `N = 2 ^ k s` with running minima, for every `r₀` and every interval
of length `n ∈ [a N, N]` some length `L = 2 ^ (k s - 2 r)`, `r₀ ≤ r ≤ 2 r₀`, and some offset have
the following property. The sum of `θ² - P(u ↔ w)` over the pairs two or three blocks apart is at
most `C L²`, where `C` does not depend on `r₀`. -/
theorem exists_good_mesh (hK : Summable K) {β : ℝ} (hβ : 0 < β)
    (hlim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop (𝓝 β)) {c : ℝ} (hc : 0 < c) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hmin : RunningMinima K c k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (r₀ : ℕ), 1 ≤ a * 2 ^ r₀ → ∀ᶠ s in atTop, ∀ n : ℕ,
      a * 2 ^ k s ≤ n → n ≤ 2 ^ k s → ∃ r, r₀ ≤ r ∧ r ≤ 2 * r₀ ∧ 2 * r ≤ k s ∧
        ∃ o < 2 ^ (k s - 2 * r), (∑ e : IntervalEdge n,
          if Apart (2 ^ (k s - 2 * r)) o e.1.1 e.1.2 then
            theta K ^ 2 - linkProb (interval n) (rate K n) e.1.1 e.1.2 else 0) ≤
          C * ((2 ^ (k s - 2 * r) : ℕ) : ℝ) ^ 2 := by
  lift β to ℝ≥0 using hβ.le
  have hβ' : (0 : ℝ) < β / 2 := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_const_lt (half_lt_self hβ))
  refine ⟨16 * (2 * (β / 2 : ℝ) + 4 * c) / (β / 2 : ℝ), by positivity, fun a r₀ ha ↦ ?_⟩
  have hη : (0 : ℝ) < ((2 : ℝ) ^ (4 * r₀))⁻¹ := by positivity
  obtain ⟨δ, hδ, hresp⟩ := deletion_response hK hη
  have hlarge : ∀ᶠ s in atTop, max (max R₀ 1) (⌈(β / 2 : ℝ) / δ⌉₊) ≤ 2 ^ (k s - 4 * r₀) ∧
      4 * r₀ ≤ k s := by
    have h₁ : Tendsto (fun s ↦ k s - 4 * r₀) atTop atTop := (tendsto_sub_atTop_nat _).comp hk
    exact (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h₁).eventually_ge_atTop _).and
      (hk.eventually_ge_atTop _)
  filter_upwards [hlarge] with s ⟨hs, hks⟩ n han hnN
  set m := 2 ^ (k s - 4 * r₀) with hm
  have hmR : R₀ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hm₀ : 0 < m := by positivity
  have hm₀' : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  have hmδ : (β / 2 : ℝ) / m ≤ δ := by
    rw [div_le_iff₀ hm₀', ← div_le_iff₀' hδ]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hs))
  have hNm : ((2 ^ k s : ℕ) : ℝ) = m * 2 ^ (4 * r₀) := by
    rw [hm]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hks]
  let L : ℕ → ℕ := fun r ↦ 2 ^ (k s - 2 * r)
  let S := Icc r₀ (2 * r₀)
  have hL : ∀ r ∈ S, ∀ r' ∈ S, r < r' → 4 * L r' ≤ L r := by
    intro r hr r' hr' h
    have h₁ := mem_Icc.mp hr'
    have h₂ := mem_Icc.mp hr
    change 4 * 2 ^ (k s - 2 * r') ≤ 2 ^ (k s - 2 * r)
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hmL : ∀ r ∈ S, m ≤ L r := fun r hr ↦ by
    have := mem_Icc.mp hr
    exact Nat.pow_le_pow_right two_pos (by omega)
  let D := tents S L (β / 2)
  have hDd (d : ℕ) : (D (d + 1) : ℝ) ≤ (β / 2 : ℝ) * tail m d := by
    unfold tail
    split_ifs with h
    · have := NNReal.coe_le_coe.mpr (tents_le (b := β / 2) hL (d + 1))
      push_cast at this ⊢
      rwa [div_eq_mul_inv _ (((d : ℝ) + 1) ^ 2)] at this
    · rw [mul_zero]
      exact (congrArg NNReal.toReal (tents_eq_zero hmL (by omega))).le
  have hDK : D ≤ K := fun d ↦ by
    by_cases h : d ≤ m
    · exact (tents_eq_zero hmL h).trans_le zero_le
    · have h₁ := hR₀ d (by omega)
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      refine (tents_le hL d).trans (NNReal.coe_le_coe.mp ?_)
      push_cast
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact h₁.le
  have hl : ∑' d, (D (d + 1) : ℝ) ≤ (β / 2 : ℝ) / m := by
    have h₁ := (summable_tail hm₀).mul_left (β / 2 : ℝ)
    refine ((h₁.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) hDd).tsum_le_tsum hDd h₁).trans ?_
    rw [(summable_tail hm₀).tsum_mul_left, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (tsum_tail_le hm₀) hβ'.le
  have hl₀ : 0 ≤ ∑' d, (D (d + 1) : ℝ) := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hmn : m ≤ n := by
    have h₁ : (1 : ℝ) ≤ a * 2 ^ (4 * r₀) := by
      have ha₀ : 0 < a := by
        by_contra h
        have : a * 2 ^ r₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
        linarith
      refine ha.trans (mul_le_mul_of_nonneg_left ?_ ha₀.le)
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h₂ : (2 : ℝ) ^ k s = m * 2 ^ (4 * r₀) := by rw [← hNm]; push_cast; rfl
    rw [h₂] at han
    refine Nat.cast_le (α := ℝ).mp (le_trans ?_ han)
    nlinarith
  have key := sum_defect_le hK hDK hmn hnN hη.le (hmin s (4 * r₀) hks)
    (hresp D hDK (hl.trans hmδ))
  rw [sum_tents] at key
  have hbound : (theta K ^ 2 * m + ((2 : ℝ) ^ (4 * r₀))⁻¹ * n) * (∑' d, (D (d + 1) : ℝ)) ≤
      2 * (β / 2 : ℝ) := by
    have h₁ : theta K ^ 2 * m ≤ m :=
      mul_le_of_le_one_left hm₀'.le (pow_le_one₀ (theta_nonneg K) (theta_le_one K))
    have h₂ : ((2 : ℝ) ^ (4 * r₀))⁻¹ * n ≤ m := by
      rw [inv_mul_le_iff₀ (by positivity), mul_comm, ← hNm]
      exact Nat.cast_le.mpr hnN
    calc _ ≤ (m + m : ℝ) * ((β / 2 : ℝ) / m) :=
          mul_le_mul (add_le_add h₁ h₂) hl hl₀ (by positivity)
      _ = 2 * (β / 2 : ℝ) := by field_simp; norm_num
  by_contra hno
  push Not at hno
  have hlow : ∀ r ∈ S, 2 * (β / 2 : ℝ) + 4 * c ≤ ((β / 2 : ℝ≥0) : ℝ) / 16 / (L r : ℝ) ^ 3 *
      ∑ o ∈ range (L r), ∑ e : IntervalEdge n, if Apart (L r) o e.1.1 e.1.2 then
        theta K ^ 2 - linkProb (interval n) (rate K n) e.1.1 e.1.2 else 0 := by
    intro r hr
    have hr' := mem_Icc.mp hr
    have hLr : (0 : ℝ) < L r := Nat.cast_pos.mpr (by positivity)
    have h₁ := card_nsmul_le_sum (range (L r)) _ _ fun o ho ↦
      (hno r hr'.1 hr'.2 (by omega) o (mem_range.mp ho)).le
    rw [card_range, nsmul_eq_mul] at h₁
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity))
    change _ = ((β / 2 : ℝ≥0) : ℝ) / 16 / (L r : ℝ) ^ 3 * ((L r : ℝ) *
      (16 * (2 * (β / 2 : ℝ) + 4 * c) / (β / 2 : ℝ) * (L r : ℝ) ^ 2))
    push_cast
    field_simp
  have hsum := card_nsmul_le_sum S _ _ hlow
  rw [Nat.card_Icc, nsmul_eq_mul, show 2 * r₀ + 1 - r₀ = r₀ + 1 by omega] at hsum
  have h₃ := hsum.trans (key.trans (add_le_add_left hbound _))
  push_cast at h₃
  have : 0 ≤ (r₀ : ℝ) * β := by positivity
  nlinarith

end StatMech.Excess
