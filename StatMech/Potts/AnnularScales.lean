module

public import StatMech.Potts.LocalGluing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing dyadic annuli at a fixed radius ratio

Two families of dyadic annuli each cost a factor of `2 ^ k`. The depth depends only on
the ratio `r`, so the same error applies as the outer radius and then the box size grow.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox

private theorem dyadicDepth :
    ∃ d : ℝ → ℕ, Tendsto d (𝓝[>] 0) atTop ∧
      ∀ᶠ r in 𝓝[>] 0, 0 < d r ∧ (2 : ℝ) ^ d r * 2 ^ d r * 32 * r ≤ 1 := by
  let b (r : ℝ) := ⌊r⁻¹ / 32⌋₊
  let d (r : ℝ) := Nat.log 4 (b r)
  have hb : Tendsto b (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.atTop_div_const (by norm_num))
  have hd : Tendsto d (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [hb.eventually (eventually_ge_atTop (4 ^ j))] with r hr
    exact Nat.le_log_of_pow_le (by norm_num) hr
  refine ⟨d, hd, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0)] with r hr hb' hd'
  change 0 < r at hr
  have h : (4 : ℝ) ^ d r ≤ (b r : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 4 hb'.ne'
  have h' : (4 : ℝ) ^ d r ≤ r⁻¹ / 32 := h.trans (Nat.floor_le (by positivity))
  refine ⟨hd', ?_⟩
  rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mp h')
    hr.le).trans_eq (inv_mul_cancel₀ hr.ne')

private theorem dyadicRadii {k : ℕ} {R r : ℝ} (hR : 0 < R) (hu : 1 ≤ R * r)
    (hk : (2 : ℝ) ^ k * 2 ^ k * 32 * r ≤ 1) :
    ∃ a n : ℕ, R * r ≤ a ∧ 2 * (2 ^ k * a) ≤ n ∧
      ((2 * (2 ^ k * (4 * n)) : ℕ) : ℝ) ≤ R ∧ R * r < n ∧ (n : ℝ) ≤ R := by
  let a := ⌈R * r⌉₊
  let n := 2 * (2 ^ k * a)
  have ha : R * r ≤ (a : ℝ) := Nat.le_ceil _
  have hceil : (a : ℝ) ≤ 2 * (R * r) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith only [hu])
  have hfit : ((2 * (2 ^ k * (4 * n)) : ℕ) : ℝ) ≤ R := by
    dsimp [n]
    push_cast
    calc
      _ = 16 * (2 ^ k * 2 ^ k) * (a : ℝ) := by ring
      _ ≤ 16 * (2 ^ k * 2 ^ k) * (2 * (R * r)) :=
        mul_le_mul_of_nonneg_left hceil (by positivity)
      _ = 2 ^ k * 2 ^ k * 32 * r * R := by ring
      _ ≤ R := mul_le_of_le_one_left hR.le hk
  refine ⟨a, n, ha, le_rfl, hfit, ?_, ?_⟩
  · have hpow : (a : ℝ) ≤ 2 ^ k * (a : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two)
    dsimp [n]
    push_cast
    linarith only [hu, ha, hpow]
  apply le_trans _ hfit
  exact_mod_cast show n ≤ 2 * (2 ^ k * (4 * n)) from
    (Nat.le_mul_of_pos_left n (by decide : 0 < 4)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ k)).trans
        (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))

/-- Uniform finite-box bridge and gluing estimates at each positive dyadic depth imply
the annular cut comparison. The minimum scale `N` is fixed before choosing the radius ratio. -/
theorem annularCuts_of_dyadic {δ C : ℝ} {N : ℕ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hc : 0 ≤ C)
    (h : ∀ (k : ℕ), 0 < k → ∀ {u R S : ℝ} {a n : ℕ}, 0 < u → u ≤ (a : ℝ) → N ≤ a →
      2 * (2 ^ k * a) ≤ n → ((2 * (2 ^ k * (4 * n)) : ℕ) : ℝ) ≤ R → R ≤ S →
      ∀ᶠ m in atTop, Increasing.Bridge u n R ((1 - δ) ^ k * C) m ∧
        Increasing.Bridge u n S ((1 - δ) ^ k * C) m ∧
        Increasing.Glued u n R S ((1 - δ) ^ k * C) m) : AnnularCuts := by
  obtain ⟨d, hlim, hdepth⟩ := dyadicDepth
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1)
    (sub_lt_self (1 : ℝ) hd)
  intro t ht
  refine ⟨fun r ↦ (1 - δ) ^ d r * C, ?_, ?_⟩
  · simpa only [Function.comp_def, zero_mul] using (hpow.comp hlim).mul_const C
  filter_upwards [self_mem_nhdsWithin, hdepth] with r hr hk
  change 0 < r at hr
  refine ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr hd1) _) hc, ?_⟩
  have hu : Tendsto (fun R : ℝ ↦ R * r) atTop atTop := tendsto_id.atTop_mul_const hr
  filter_upwards [eventually_gt_atTop 0, hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (N : ℝ))] with R hR hu1 huN
  obtain ⟨a, n, ha, hn, hfit, hlow, hhigh⟩ := dyadicRadii hR hu1 hk.2
  have hNa : N ≤ a := by exact_mod_cast huN.trans ha
  have hs : R ≤ t * R := le_mul_of_one_le_left hR.le ht.le
  have hm := h (d r) hk.1 (mul_pos hR hr) ha hNa hn hfit hs
  refine ⟨n, hlow, hhigh, ?_⟩
  have cuts := Increasing.eventually_cuts (mul_pos hR hr) hR hs (hm.mono fun _ e ↦ e.2.2)
  filter_upwards [hm, cuts] with m e cut
  exact ⟨e.1, e.2.1, cut⟩

end StatMech.ThreeState.SquareBox
