module

public import StatMech.Percolation.HeavierKernels.Defs

/-!
# Lower bounds for the levels

If a fixed proportion of the rates up to `2 ^ i` is at least `a i`, then the condition on the large
couplings follows once `Φ(2 ^ k)` is a small fraction of `2 ^ m ∑ 4 ^ i a i`, summed over
`i ≤ k - m`. The running minimum is one choice of `a`.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

namespace RegularLevels

/-- If a proportion `δ` of the rates up to `2 ^ i` is at least `a`, then a proportion `δ / 2 ^ m` of
those up to `2 ^ (i + m)` is. -/
theorem le_level_of_card {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {a : ℝ} {i : ℕ}
    (h : δ * 2 ^ i ≤ #{d ∈ Icc 1 (2 ^ i) | a ≤ J d}) (m : ℕ) :
    a ≤ level J (δ / 2 ^ m) (2 ^ (i + m)) := by
  refine (Real.le_coe_toNNReal a).trans (NNReal.coe_le_coe.mpr ?_)
  rw [le_level_iff (by positivity) ((div_le_self hδ.le (one_le_pow₀ one_le_two)).trans hδ')
    (by positivity)]
  have : δ / 2 ^ m * ((2 ^ (i + m) : ℕ) : ℝ) = δ * 2 ^ i := by
    push_cast [pow_add]
    field_simp
  rw [this]
  refine h.trans (Nat.cast_le.mpr (card_le_card fun d hd ↦ ?_))
  obtain ⟨hd, ha⟩ := mem_filter.mp hd
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁, h₂.trans (Nat.pow_le_pow_right two_pos (by omega))⟩,
    Real.toNNReal_le_iff_le_coe.mpr ha⟩

theorem le_sum_level {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {a : ℕ → ℝ} {i₀ : ℕ}
    (h : ∀ i ≥ i₀, δ * 2 ^ i ≤ #{d ∈ Icc 1 (2 ^ i) | a i ≤ J d}) {m k : ℕ} (hm : m ≤ k) :
    δ * 2 ^ m * ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * a i ≤
      δ / 2 ^ m * ∑ j ∈ range (k + 1), 4 ^ j * (level J (δ / 2 ^ m) (2 ^ j) : ℝ) := by
  have h₁ : ∑ i ∈ Ico i₀ (k + 1 - m), (4 : ℝ) ^ (i + m) *
      (level J (δ / 2 ^ m) (2 ^ (i + m)) : ℝ) ≤
      ∑ j ∈ range (k + 1), 4 ^ j * (level J (δ / 2 ^ m) (2 ^ j) : ℝ) := by
    rw [sum_Ico_add' (fun j ↦ (4 : ℝ) ^ j * (level J (δ / 2 ^ m) (2 ^ j) : ℝ)) i₀ (k + 1 - m) m]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ by positivity
    simp only [mem_Ico, mem_range] at hj ⊢
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have := le_level_of_card hδ hδ' (h i (mem_Ico.mp hi).1) m
  calc δ * 2 ^ m * (4 ^ i * a i) = δ / 2 ^ m * (4 ^ (i + m) * a i) := by
        rw [pow_add, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ _ := by gcongr

theorem tendsto_sum {b : ℕ → ℝ} {i₀ : ℕ} (h : ∀ i ≥ i₀, 1 ≤ b i) (m : ℕ) :
    Tendsto (fun k ↦ ∑ i ∈ Ico i₀ (k + 1 - m), b i) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_)
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat (m + i₀)))
  have := card_nsmul_le_sum (Ico i₀ (k + 1 - m)) b 1 fun i hi ↦ h i (mem_Ico.mp hi).1
  rw [Nat.card_Ico, nsmul_one] at this
  exact (Nat.cast_le.mpr (by grind : k - (m + i₀) ≤ k + 1 - m - i₀)).trans this

/-- The condition on the large couplings from a lower bound `a i` for a proportion `δ` of the rates
up to `2 ^ i`. -/
theorem levelCondition_of_sum {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {a : ℕ → ℝ} {i₀ : ℕ}
    (h : ∀ i ≥ i₀, δ * 2 ^ i ≤ #{d ∈ Icc 1 (2 ^ i) | a i ≤ J d})
    (ha : ∀ i ≥ i₀, 1 ≤ 4 ^ i * a i)
    (hΦ : ∀ c : ℝ, 0 < c → ∃ (m : ℕ) (B : ℝ), ∃ᶠ k in atTop,
      crossing J (2 ^ k) ≤ B + c * (2 ^ m * ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * a i)) :
    LevelCondition J := by
  intro κ hκ
  obtain ⟨m, B, hB⟩ := hΦ (κ * δ / 2) (by positivity)
  refine ⟨δ / 2 ^ m, by positivity, (div_le_self hδ.le (one_le_pow₀ one_le_two)).trans_lt hδ', ?_⟩
  have hlarge := ((tendsto_sum ha m).const_mul_atTop
    (by positivity : 0 < κ * δ / 2 * 2 ^ m)).eventually_ge_atTop B
  refine (hB.and_eventually (hlarge.and (eventually_ge_atTop m))).mono fun k hk ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := hk
  have := mul_le_mul_of_nonneg_left (le_sum_level hδ hδ'.le h h₃) hκ.le
  linarith

end RegularLevels

open RegularLevels

/-- **Running minimum.** The condition on the large couplings follows if
`inf_m liminf_k 2^{-m} Φ(2^k) / ∑_{j ≤ k - m} 4^j a_j = 0`, where `a_j` is the minimum of `J d` over
`n₀ ≤ d ≤ 2^j`. -/
theorem levelCondition_of_min
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {n₀ : ℕ}
    (hn₀ : ∀ d ≥ n₀, 0 < J d)
    (h : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∃ᶠ k in atTop, crossing J (2 ^ k) ≤
      δ * (2 ^ m * ∑ j ∈ range (k - m + 1),
        4 ^ j * ((sInf (J '' Set.Icc n₀ (2 ^ j)) : ℝ≥0) : ℝ))) : LevelCondition J := by
  have hmin : ∀ᶠ M : ℕ in atTop, 1 ≤ (M : ℝ) ^ 2 * ((sInf (J '' Set.Icc n₀ M) : ℝ≥0) : ℝ) := by
    obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop 1)
    obtain ⟨e, he, hmin⟩ := exists_min_image (Icc n₀ (max n₀ d₀)) J ⟨n₀, by simp⟩
    have hpos : (0 : ℝ) < J e := NNReal.coe_pos.mpr (hn₀ e (mem_Icc.mp he).1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (J e : ℝ)),
      eventually_ge_atTop (max 1 n₀)] with M hM hM₀
    have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_left 1 n₀).trans hM₀
    obtain ⟨d, ⟨hd, hdM⟩, hdJ⟩ := Set.Nonempty.csInf_mem
      (s := J '' Set.Icc n₀ M) ⟨J n₀, n₀, ⟨le_rfl, (le_max_right 1 n₀).trans hM₀⟩, rfl⟩
      ((Set.finite_Icc _ _).image _)
    rw [← hdJ]
    rcases le_total d (max n₀ d₀) with hle | hle
    · have h₁ : (J e : ℝ) ≤ J d := hmin d (mem_Icc.mpr ⟨hd, hle⟩)
      rw [div_le_iff₀ hpos] at hM
      nlinarith
    · refine (hd₀ d ((le_max_right _ _).trans hle)).trans ?_
      have : (d : ℝ) ≤ M := Nat.cast_le.mpr hdM
      gcongr
  have hcard (M : ℕ) (hM : 2 * n₀ ≤ M) :
      1 / 2 * (M : ℝ) ≤ #{d ∈ Icc 1 M | ((sInf (J '' Set.Icc n₀ M) : ℝ≥0) : ℝ) ≤ J d} := by
    have hsub : Icc (max 1 n₀) M ⊆
        {d ∈ Icc 1 M | ((sInf (J '' Set.Icc n₀ M) : ℝ≥0) : ℝ) ≤ J d} := fun d hd ↦ by
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(le_max_left _ _).trans h₁, h₂⟩, NNReal.coe_le_coe.mpr
        (csInf_le (OrderBot.bddBelow _) ⟨d, ⟨(le_max_right _ _).trans h₁, h₂⟩, rfl⟩)⟩
    have key (n : ℕ) (hn : M + 1 - max 1 n₀ ≤ n) : 1 / 2 * (M : ℝ) ≤ n := by
      have : (M : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : M ≤ 2 * n)
      linarith
    exact key _ ((Nat.card_Icc _ _).symm.le.trans (card_le_card hsub))
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((hpow.eventually hmin).and
    (hpow.eventually_ge_atTop (2 * n₀)))
  refine levelCondition_of_sum (δ := 1 / 2) (by norm_num) (by norm_num)
    (a := fun i ↦ ((sInf (J '' Set.Icc n₀ (2 ^ i)) : ℝ≥0) : ℝ)) (i₀ := i₀)
    (fun i hi ↦ by simpa using hcard (2 ^ i) (hi₀ i hi).2) (fun i hi ↦ ?_) fun c hc ↦ ?_
  · have := (hi₀ i hi).1
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm i, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  · obtain ⟨m, hm⟩ := h c hc
    refine ⟨m, c * (2 ^ m * ∑ i ∈ range i₀, 4 ^ i * ((sInf (J '' Set.Icc n₀ (2 ^ i)) : ℝ≥0) : ℝ)),
      (hm.and_eventually (eventually_ge_atTop (m + i₀))).mono fun k hk ↦ hk.1.trans_eq ?_⟩
    have := hk.2
    rw [show k - m + 1 = k + 1 - m by omega, ← sum_range_add_sum_Ico _ (by omega : i₀ ≤ k + 1 - m)]
    ring

end StatMech.Excess
