module

public import StatMech.Percolation.HeavierKernels.Defs

/-!
# The size of the large couplings and the choice of scale

For a summable `J` with `d² J d → ∞` the `⌈ε N⌉`-th largest rate `b` among `J 1, …, J N` satisfies
`N b → 0` and `N² b → ∞`. A sequence that is infinitely often small compared with a divergent sum
has infinitely many increments that are small compared with the terms of the sum.
-/
@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
namespace StatMech.Excess.LayerLevel

variable {J : ℕ → ℝ≥0} {ε : ℝ}

/-- For kernels heavier than the inverse square, `N²` times the `⌈ε N⌉`-th largest rate up to `N`
diverges. -/
theorem tendsto_sq_mul_level (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop)
    (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * level J ε N) atTop atTop := by
  refine tendsto_atTop.mpr fun A ↦ ?_
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (max A 0))
  have h1 : ∀ᶠ N : ℕ in atTop, (d₀ : ℝ) ≤ (1 - ε) * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hε')).eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop (d₀ + 1)] with N hN hN'
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let t : ℝ≥0 := ⟨max A 0 / (N : ℝ) ^ 2, by positivity⟩
  have ht : t ≤ level J ε N := by
    refine (le_level_iff hε hε'.le (by omega)).mpr ?_
    have hsub : Icc (d₀ + 1) N ⊆ {d ∈ Icc 1 N | t ≤ J d} := fun d hd ↦ by
      have hd := mem_Icc.mp hd
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), NNReal.coe_le_coe.mp ?_⟩
      change max A 0 / (N : ℝ) ^ 2 ≤ J d
      rw [div_le_iff₀ (by positivity), mul_comm]
      refine (hd₀ d (by omega)).trans ?_
      have : (d : ℝ) ≤ N := Nat.cast_le.mpr hd.2
      gcongr
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
    rw [Nat.card_Icc, show N + 1 - (d₀ + 1) = N - d₀ by omega, Nat.cast_sub (by omega)]
    linarith
  have h2 : max A 0 / (N : ℝ) ^ 2 ≤ level J ε N := NNReal.coe_le_coe.mpr ht
  rw [div_le_iff₀ (by positivity), mul_comm] at h2
  exact (le_max_left A 0).trans h2

/-- For summable kernels, `N` times the `⌈ε N⌉`-th largest rate up to `N` tends to `0`. -/
theorem tendsto_mul_level (hJ : Summable J) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * level J ε N) atTop (𝓝 0) := by
  have hJ' : Summable fun d ↦ (J d : ℝ) := NNReal.summable_coe.mpr hJ
  have hM : Tendsto (fun N : ℕ ↦ ⌊ε / 2 * N⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)))
  have hlim := ((tendsto_sum_nat_add fun d ↦ (J d : ℝ)).comp hM).const_mul (2 / ε)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  set b := level J ε N
  set M := ⌊ε / 2 * N⌋₊
  have hM' : (M : ℝ) ≤ ε / 2 * N := Nat.floor_le (by positivity)
  have hcount := (le_level_iff hε hε' hN).mp (le_refl b)
  set S : Finset ℕ := {d ∈ Icc 1 N | b ≤ J d}
  have hsplit : S.card ≤ M + (S.filter fun d ↦ M + 1 ≤ d).card := by
    rw [← card_filter_add_card_filter_not (s := S) fun d ↦ M + 1 ≤ d, add_comm]
    refine Nat.add_le_add_right ?_ _
    refine (card_le_card (t := Icc 1 M) fun d hd ↦ ?_).trans_eq (by simp)
    obtain ⟨h1, h2⟩ := mem_filter.mp hd
    have := mem_Icc.mp (mem_filter.mp h1).1
    exact mem_Icc.mpr (by omega)
  have h1 : ε / 2 * N ≤ (S.filter fun d ↦ M + 1 ≤ d).card := by
    have : (S.card : ℝ) ≤ M + (S.filter fun d ↦ M + 1 ≤ d).card := by exact_mod_cast hsplit
    linarith
  have h2 : ((S.filter fun d ↦ M + 1 ≤ d).card : ℝ) * b ≤ ∑' k, (J (k + (M + 1)) : ℝ) := by
    rw [← nsmul_eq_mul]
    calc _ ≤ ∑ d ∈ S.filter fun d ↦ M + 1 ≤ d, (J d : ℝ) :=
          card_nsmul_le_sum _ _ _ fun d hd ↦
            NNReal.coe_le_coe.mpr (mem_filter.mp (mem_filter.mp hd).1).2
      _ ≤ ∑ d ∈ Ico (M + 1) (N + 1), (J d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            obtain ⟨h1, h2⟩ := mem_filter.mp hd
            have := mem_Icc.mp (mem_filter.mp h1).1
            exact mem_Ico.mpr (by omega)) fun _ _ _ ↦ NNReal.coe_nonneg _
      _ = ∑ k ∈ range (N + 1 - (M + 1)), (J (k + (M + 1)) : ℝ) := by
          rw [sum_Ico_eq_sum_range]
          exact sum_congr rfl fun k _ ↦ by rw [add_comm]
      _ ≤ _ := ((_root_.summable_nat_add_iff (M + 1)).mpr hJ').sum_le_tsum _
          fun _ _ ↦ NNReal.coe_nonneg _
  have h3 := (mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg b)).trans h2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / ε)
  refine le_trans (le_of_eq ?_) h4
  field_simp

/-- If `c k` is infinitely often at most `κ / 2` times the sum of the first terms of a divergent
sequence `g`, then infinitely many increments of `c` are at most `κ` times the term of `g`. -/
theorem frequently_step_le {c g : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hc : ∀ k, 0 ≤ c k)
    (hg : ∀ k, 0 ≤ g k) (hlim : Tendsto g atTop atTop)
    (h : ∃ᶠ k in atTop, c k ≤ κ / 2 * ∑ j ∈ range (k + 1), g j) :
    ∃ᶠ k in atTop, c (k + 1) - c k ≤ κ * g (k + 1) := by
  by_contra hno
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (not_frequently.mp hno)
  set S : ℕ → ℝ := fun k ↦ ∑ j ∈ range (k + 1), g j
  have hgrow (k : ℕ) (hk : k₁ ≤ k) : κ * (S k - S k₁) ≤ c k := by
    induction k, hk using Nat.le_induction with
    | base => simpa using hc k₁
    | succ k hk ih =>
      have h1 := not_le.mp (hk₁ k hk)
      have h2 : S (k + 1) = S k + g (k + 1) := sum_range_succ _ _
      rw [h2]
      linarith
  have hS : Tendsto S atTop atTop := tendsto_atTop_mono (fun k ↦
    single_le_sum (fun j _ ↦ hg j) (mem_range.mpr k.lt_succ_self)) hlim
  obtain ⟨k, hk, hk2, hk3⟩ := (h.and_eventually
    ((hS.eventually_gt_atTop (2 * S k₁)).and (eventually_ge_atTop k₁))).exists
  have h1 := (hgrow k hk3).trans hk
  change κ * (S k - S k₁) ≤ κ / 2 * S k at h1
  nlinarith

end StatMech.Excess.LayerLevel
