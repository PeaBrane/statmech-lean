module

public import StatMech.Ising.Chain.Volume
public import StatMech.Ising.Chain.JoiningBlocks
public import StatMech.Ising.Chain.JoiningSmall

/-!
# Order below a coupling with dense blocks

For couplings `J` with `d² J d → ∞`: if `β J` has dense blocks, then the spontaneous magnetization
is positive at some `β' < β`. The critical inverse temperature is positive and finite.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
open StatMech.RandomCurrent (spin)
open StatMech.RandomCurrent.Mixing (event)
open StatMech.Excess
namespace StatMech.IsingChain

variable {J K : ℕ → ℝ≥0}

/-- If spins far from the ends of intervals have means bounded below, the magnetization is
positive. -/
theorem magnetization_pos_of_ordered (hK : Summable K) (h : Ordered K) :
    0 < magnetization K 0 := by
  obtain ⟨δ, hδ, h⟩ := h
  refine hδ.trans_le (le_ciInf fun n ↦ ?_)
  obtain ⟨N, i, h1, h2, h3⟩ := h n
  exact h3.trans (mean_le_middle hK le_rfl i h1 h2)

open JoiningBlocks

/-- **Order below `β`.** If `J` is summable, `d² J d → ∞` and `β J` has dense blocks, then the
spontaneous magnetization is positive at some `β' < β`. -/
theorem exists_lt_spontaneous_pos (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {β : ℝ} (hβ : 0 < β)
    (h : DenseBlocks (β.toNNReal • J)) :
    ∃ β' : ℝ, 0 ≤ β' ∧ β' < β ∧ 0 < spontaneous J β' := by
  obtain ⟨η, hη, hN⟩ := h
  simp only [event_line] at hN
  obtain ⟨pstar, D, h1, hcrit⟩ := ordered_of_large_component
  have hη1 : η ≤ 1 := by
    obtain ⟨N, hN⟩ := hN.exists
    exact hN.trans (event_le_one _ _)
  -- Enough blocks to have a large component in one of them.
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℕ, (1 - η) ^ q < 1 - pstar ∧ 0 < q := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - η) (by linarith) (by linarith)
    exact ((hlim.eventually_lt_const (sub_pos.mpr h1)).and (eventually_gt_atTop 0)).exists
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η / q := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact (div_le_self hη.le hq1).trans hη1
  obtain ⟨b, hbt, hb0⟩ : ∃ b : ℝ, b * t ^ 2 = max 2 (16 * D) ∧ 0 < b :=
    ⟨max 2 (16 * D) / t ^ 2, div_mul_cancel₀ _ (by positivity),
      div_pos (zero_lt_two.trans_le (le_max_left _ _)) (by positivity)⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (2 * b / β))
  -- A long block, made of `q` blocks of length `N`.
  obtain ⟨L, hL0, hLn, hdense⟩ : ∃ L : ℕ, 0 < L ∧ 2 * n₀ ≤ t * L ∧
      pstar < event (chainFK (β.toNNReal • J) L) (HasLarge L (t * L)) := by
    have hlarge : ∀ᶠ N : ℕ in atTop, 2 * n₀ ≤ η * N ∧ 0 < N :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop _).and
        (eventually_gt_atTop 0)
    obtain ⟨N, hN, hNn, hN0⟩ := (hN.and_eventually hlarge).exists
    have hsize : t * ((q * N : ℕ) : ℝ) = η * N := by
      rw [ht]
      push_cast
      field_simp
    refine ⟨q * N, Nat.mul_pos hq0 hN0, hNn.trans_eq hsize.symm, ?_⟩
    rw [hsize]
    linarith [one_sub_pow_le (β.toNNReal • J) q hN]
  -- The component is still likely slightly below `β`.
  have hcont : Tendsto (fun r : ℝ ↦ event (chainFK (r.toNNReal • J) L) (HasLarge L (t * L)))
      (𝓝[<] β) (𝓝 (event (chainFK (β.toNNReal • J) L) (HasLarge L (t * L)))) :=
    (((continuous_event J L _).comp continuous_real_toNNReal).tendsto β).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hrβ, hrlt⟩ := ((hcont.eventually_const_lt hdense).and
    (Ioo_mem_nhdsLT (show β / 2 < β by linarith))).exists
  have hr0 : 0 ≤ r := by linarith
  refine ⟨r, hr0, hrlt, ?_⟩
  have hsum : Summable (r.toNNReal • J) := Volume.summable_smul hJ _
  rw [spontaneous_eq hr0]
  refine magnetization_pos_of_ordered hsum (hcrit (r.toNNReal • J) L n₀ b t hsum hL0 ht0.le ht1
    hLn ((le_max_left _ _).trans_eq hbt.symm) ((le_max_right _ _).trans_eq hbt.symm)
    (fun d hd ↦ ?_) hr.le)
  have h2 := hn₀ d hd
  rw [div_le_iff₀ hβ] at h2
  have h3 : 0 ≤ (d : ℝ) ^ 2 * J d := by positivity
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal r hr0]
  nlinarith

/-- For `d² J d → ∞` the critical point is positive and there is an ordered phase. -/
theorem critical_pos_of_heavy (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) :
    0 < critical J ∧ ∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneous J β := by
  have hex : ∃ β : ℝ, 0 ≤ β ∧ 0 < spontaneous J β := by
    obtain ⟨pstar, D, h1, hcrit⟩ := ordered_of_large_component
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop 1)
    set n₀ := max n₁ 1
    have hn0 : 0 < n₀ := one_pos.trans_le (le_max_right n₁ 1)
    have hn (d : ℕ) (hd : n₀ ≤ d) : 1 ≤ (d : ℝ) ^ 2 * J d := hn₁ d ((le_max_left _ _).trans hd)
    have hpos (d : ℕ) (hd : n₀ ≤ d) : 0 < J d := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      have := hn d hd
      rw [h0, NNReal.coe_zero, mul_zero] at this
      linarith
    obtain ⟨β, hβ, hβ2, hβD⟩ := ((tendsto_event (M := 2 * n₀ + 1) hn0 (by omega)
      hpos).eventually_const_lt h1 |>.and
        (((NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop (2 : ℝ)).and
          ((NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop (16 * D)))).exists
    simp only [id] at hβ2 hβD
    have hsum : Summable (β • J) := Volume.summable_smul hJ β
    refine ⟨β, β.coe_nonneg, ?_⟩
    rw [spontaneous_eq β.coe_nonneg, Real.toNNReal_coe]
    refine magnetization_pos_of_ordered hsum (hcrit (β • J) ((2 * n₀ + 1) * 1) n₀ β 1 hsum
      (by omega) zero_le_one le_rfl ?_ (by simpa using hβ2) (by simpa using hβD)
      (fun d hd ↦ ?_) hβ.le)
    · push_cast
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have := mul_le_mul_of_nonneg_left (hn d hd) β.coe_nonneg
      linarith
  refine ⟨?_, hex⟩
  set S : ℝ := ∑' d : ℕ, (J (d + 1) : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hc : 0 < 1 / (4 * (S + 1)) := by positivity
  refine hc.trans_le (le_csInf hex fun β hβ ↦ ?_)
  obtain ⟨hβ0, hβ⟩ := hβ
  by_contra! hlt
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h1 : ∑' d : ℕ, ((β.toNNReal • J) (d + 1) : ℝ) = β * S := by
    rw [hS, ← _root_.tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal β hβ0]
  have hsum : Summable (β.toNNReal • J) := Volume.summable_smul hJ _
  rw [spontaneous_eq hβ0, magnetization_eq_zero hsum (by rw [h1]; nlinarith)] at hβ
  exact lt_irrefl _ hβ

end StatMech.IsingChain
