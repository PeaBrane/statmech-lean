module

public import StatMech.Percolation.Irregular.Stretch
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# No percolation at the critical point for couplings with good stretches

Let `J` be summable with `d² J d → ∞`, without any regularity. Suppose that for arbitrarily large
`N` there is a `D` such that the couplings at distances above `D` contribute at most `(log N) ^ C`
to `Φ(N) = ∑ d, min d N * J d`, and `N ≥ D Φ(D)³ exp ((log N) ^ ε)` (`GoodStretches`). Then there is
no infinite cluster at the critical point (`theta_critical_eq_zero_of_goodStretches`), and the
density is continuous there. The sums `Φ(N)` can be as large as a power of `N`.

* `denseBlocks_of_stretch`: if there is an infinite cluster, then long intervals have clusters of
  positive density.
* `exists_lt_theta_pos_of_goodStretches`: if there is an infinite cluster at `β J`, then also at
  `β' J` for some `β' < β`.

This is Theorem 1.2 of Y. R. Pei, *Continuity for one-dimensional percolation with irregular
couplings heavier than the inverse square*, <https://doi.org/10.5281/zenodo.25610510>.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

namespace Travel
open Chain
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0}

/-! ### Terms that tend to zero -/

theorem lg_le_log (k : ℕ) : (lg k : ℝ) ≤ 2 * Real.log k + 1 := by
  have h₁ : (Nat.log 2 k : ℝ) ≤ Real.logb 2 k := Real.natLog_le_logb k 2
  have h₂ : Real.logb 2 k ≤ 2 * Real.log k := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have h₃ : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    nlinarith [Real.log_two_gt_d9]
  rw [lg]
  push_cast
  linarith

theorem tendsto_lg_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ (lg k : ℝ) / (k : ℝ) ^ r) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ r) + (x ^ r)⁻¹) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.const_mul 2).add
      (_root_.tendsto_rpow_atTop hr).inv_tendsto_atTop
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) (h₁.comp tendsto_natCast_atTop_atTop)
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, ← one_div, ← add_div]
  exact div_le_div_of_nonneg_right (lg_le_log k) (by positivity)

theorem tendsto_lg : Tendsto lg atTop atTop :=
  tendsto_atTop_mono (fun k ↦ Nat.le_succ (Nat.log 2 k)) tendsto_log_two

/-- The growth over all the levels. -/
theorem growth_rpow_le {ε η : ℝ} {A k : ℕ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (h : (1 + ε) ^ (5 * A) ≤ 2 ^ η) (hk : k ≠ 0) :
    (1 + ε) ^ (5 * (A * lg k)) ≤ 2 * (k : ℝ) ^ η := by
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (1 + ε) ^ (5 * (A * lg k)) = ((1 + ε) ^ (5 * A)) ^ lg k := by
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ ((2 : ℝ) ^ η) ^ lg k := pow_le_pow_left₀ (by positivity) h _
    _ = ((2 : ℝ) ^ lg k) ^ η := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, mul_comm]
    _ ≤ (2 * k) ^ η := Real.rpow_le_rpow (by positivity) (by exact_mod_cast two_pow_lg_le hk) hη
    _ = 2 ^ η * (k : ℝ) ^ η := Real.mul_rpow two_pos.le hk₀
    _ ≤ 2 * (k : ℝ) ^ η := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ η ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hη₁
          _ = 2 := Real.rpow_one 2

/-- The number of binary digits of a length that is much smaller than `2 ^ k`. -/
theorem lg_add_le {c x : ℝ} {n k : ℕ} (hc : 0 < c) (hn : n ≠ 0) (hx : |Real.log (2 * c)| < x)
    (h : n * Real.exp x ≤ c * 2 ^ k) : (lg n : ℝ) + x ≤ k + |Real.log (2 * c)| := by
  have h₁ : (2 : ℝ) ^ lg n * Real.exp x ≤ 2 * c * 2 ^ k := by
    have h₂ : (2 : ℝ) ^ lg n ≤ 2 * n := by exact_mod_cast two_pow_lg_le hn
    calc _ ≤ 2 * n * Real.exp x := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos x).le
      _ ≤ _ := by linarith
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (Real.exp_pos x).ne', Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at h₂
  have h₃ := le_abs_self (Real.log (2 * c))
  have h₄ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h₅ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₆ : (lg n : ℝ) ≤ k := by
    by_contra! h₆
    nlinarith
  nlinarith

/-- The sums `Φ(N)` are not bounded by `1`. -/
theorem exists_one_le_crossing (hK : Summable K)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop atTop) : ∃ N, 1 ≤ crossing K N := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop 2)
  set m := n + 1 with hm
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨2 * m, le_trans ?_ ((summable_min hK (2 * m)).sum_le_tsum (Ico m (2 * m)) fun d _ ↦
    mul_nonneg (Nat.cast_nonneg _) (K _).2)⟩
  have h₁ : ∑ _d ∈ Ico m (2 * m), 1 / (m : ℝ) = 1 := by
    rw [sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul,
      mul_one_div_cancel hm₀.ne']
  rw [← h₁]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨h₂, h₃⟩ := mem_Ico.mp hd
  have h₄ := hn (d + 1) (by omega)
  have h₅ : ((d + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast h₃
  have h₆ : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [min_eq_left h₃, div_le_iff₀ hm₀]
  refine le_of_mul_le_mul_left ?_ h₆
  have h₇ : (0 : ℝ) ≤ (d + 1 : ℕ) ^ 2 * K (d + 1) := by positivity
  nlinarith

/-- The number `g` of scales in the stretch. -/
theorem exists_count {c P : ℝ} {D k q : ℕ} (hD : 0 < D) (hΦ : 1 ≤ crossing K D) (hc : 0 < c)
    (h : D * crossing K D ^ 3 * Real.exp P ≤ c * 2 ^ k) (hq : 36 * (q : ℝ) ≤ P)
    (hP : 4 * (4 + |Real.log (2 * (8 * c))|) + 1 ≤ P) : ∃ p t g : ℕ, 1 ≤ p ∧ crossing K D ≤ p ∧
      D * p ^ 3 ≤ 2 ^ t ∧ k = 4 + t + q + g + 8 * q ∧ P / 2 ≤ g ∧ 5 * q ≤ g := by
  have habs := abs_nonneg (Real.log (2 * (8 * c)))
  set p := ⌈crossing K D⌉₊ with hp
  have hΦp : crossing K D ≤ p := Nat.le_ceil _
  have hp₁ : 1 ≤ p := by exact_mod_cast hΦ.trans hΦp
  have hp₂ : (p : ℝ) ≤ 2 * crossing K D := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hΦ)
    linarith
  set t := lg (D * p ^ 3) with ht
  have hDp : ((D * p ^ 3 : ℕ) : ℝ) * Real.exp P ≤ (8 * c) * 2 ^ k := by
    have h₁ : (p : ℝ) ^ 3 ≤ (2 * crossing K D) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp₂ 3
    calc ((D * p ^ 3 : ℕ) : ℝ) * Real.exp P = D * (p : ℝ) ^ 3 * Real.exp P := by push_cast; ring
      _ ≤ D * (2 * crossing K D) ^ 3 * Real.exp P := by gcongr
      _ = 8 * (D * crossing K D ^ 3 * Real.exp P) := by ring
      _ ≤ 8 * (c * 2 ^ k) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (8 * c) * 2 ^ k := by ring
  have ht₁ : (t : ℝ) + P ≤ k + |Real.log (2 * (8 * c))| :=
    lg_add_le (by positivity) (by positivity) (by linarith) hDp
  have hsum : 4 + t + q + 8 * q ≤ k := by
    have : ((4 + t + q + 8 * q : ℕ) : ℝ) ≤ k := by
      push_cast
      linarith [habs]
    exact_mod_cast this
  obtain ⟨g, hg⟩ : ∃ g, k = 4 + t + q + g + 8 * q := ⟨k - (4 + t + q + 8 * q), by omega⟩
  have hgP : P / 2 ≤ g := by
    have h₁ : (k : ℝ) = 4 + t + q + g + 8 * q := by exact_mod_cast hg
    linarith
  have hgq : 5 * q ≤ g := by
    have h₁ : ((5 * q : ℕ) : ℝ) ≤ g := by
      push_cast
      linarith
    exact_mod_cast h₁
  exact ⟨p, t, g, hp₁, hΦp, (lt_two_pow_lg _).le, hg, hgP, hgq⟩

/-- The bound for the mean loss tends to zero. -/
theorem growth_mul_le {B ε η θ : ℝ} {a g k q : ℕ} (hB : 0 < B) (hε : 0 ≤ ε) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hgrow : (1 + ε) ^ (5 * (a + 2)) ≤ 2 ^ (η / 2)) (hk : 0 < k) (hg : 0 < g)
    (hq : q = (a + 2) * lg k) (hgP : (k : ℝ) ^ η / 2 ≤ g)
    (h : (lg k : ℝ) / (k : ℝ) ^ (η / 2) ≤ θ / (128 * B * (a + 2 : ℕ))) :
    (1 + ε) ^ (5 * q) * (B * ((q : ℝ) / g)) ≤ θ / 32 := by
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg₀ : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  set S : ℝ := (k : ℝ) ^ (η / 2) with hS
  have hS₀ : 0 < S := by positivity
  have hSP : (k : ℝ) ^ η = S * S := by rw [hS, ← Real.rpow_add hk₀, add_halves]
  have h₁ : (1 + ε) ^ (5 * q) ≤ 2 * S := by
    rw [hq]
    exact growth_rpow_le hε (by linarith) (by linarith) hgrow hk.ne'
  have h₂ : (q : ℝ) / g ≤ 2 * q / (S * S) := by
    rw [div_le_div_iff₀ hg₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hgP (Nat.cast_nonneg (α := ℝ) q)
    rw [hSP] at this
    linarith
  calc _ ≤ 2 * S * (B * (2 * q / (S * S))) := by gcongr
    _ = 4 * B * (a + 2 : ℕ) * (lg k / S) := by
        rw [hq]
        push_cast
        field_simp
        ring
    _ ≤ 4 * B * (a + 2 : ℕ) * (θ / (128 * B * (a + 2 : ℕ))) := by gcongr
    _ = θ / 32 := by
        field_simp
        ring

/-! ### Dense blocks -/

/-- **Dense blocks.** If there is an infinite cluster, then long intervals have clusters of positive
density. -/
theorem denseBlocks_of_stretch (hK : Summable K)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop atTop) (hθ : 0 < theta K) {Λ c η : ℝ}
    {a : ℕ} (hΛ : 0 ≤ Λ) (hc : 0 < c) (hη : 0 < η) (hη₁ : η ≤ 1)
    (h : ∀ D₁ : ℕ, ∃ᶠ k : ℕ in atTop, ∃ D, D₁ ≤ D ∧
      longPart K D (2 ^ k) ≤ Λ * ((k : ℝ) + 1) ^ a ∧
      D * crossing K D ^ 3 * Real.exp ((k : ℝ) ^ η) ≤ c * 2 ^ k) : DenseBlocks K := by
  obtain ⟨C, hC, D₀, hD₀, hC₀⟩ := exists_real_sdiff_le hK hheavy hθ
  obtain ⟨D₂, hD₂⟩ := exists_one_le_crossing hK hheavy
  set ε : ℝ := η / 2 * Real.log 2 / (5 * (a + 2) : ℕ) with hεdef
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε : 0 < ε := by positivity
  have hgrow : (1 + ε) ^ (5 * (a + 2)) ≤ 2 ^ (η / 2) := by
    calc (1 + ε) ^ (5 * (a + 2)) ≤ Real.exp ε ^ (5 * (a + 2)) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) _
      _ = 2 ^ (η / 2) := by
          rw [← Real.exp_nat_mul, hεdef, mul_div_cancel₀ _ (by positivity),
            Real.rpow_def_of_pos two_pos, mul_comm]
  obtain ⟨β, μ, c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ :=
    exists_constants (show 0 < theta K / 50 by positivity) hε
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (4 / 3 * (β : ℝ)))
  set E := C * (12 + 20 * Λ) with hE
  have hE₀ : 0 < E := by positivity
  set B := 8 / theta K * (416 + 8 * (10 + E)) + 11 with hB
  have hB₀ : 0 < B := by positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hη₂ : 0 < η / 2 := by positivity
  have hpow := (_root_.tendsto_rpow_atTop hη).comp hcast
  have hlgcast := hcast.comp tendsto_lg
  refine ⟨theta K / 16, by positivity, frequently_atTop.mpr fun N₀ ↦ ?_⟩
  obtain ⟨k, ⟨D, hDD, hl, hDk⟩, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ :=
    ((h (max D₀ D₂)).and_eventually
    ((eventually_ge_atTop 2).and
    (((tendsto_lg_div_rpow hη).eventually_le_const
      (show (0 : ℝ) < 1 / (36 * (a + 2) : ℕ) by positivity)).and
    ((tendsto_lg.eventually_ge_atTop d₀).and
    ((hlgcast.eventually_ge_atTop (β : ℝ)).and
    ((hcast.eventually_ge_atTop (2 * E / theta K)).and
    ((hcast.eventually_ge_atTop (32 / (theta K / 50) ^ 2)).and
    ((hcast.eventually_ge_atTop (8 / μ ^ 2)).and
    ((eventually_rough_le (show 0 < (theta K / 200) ^ 2 by positivity)).and
    (((tendsto_lg_div_rpow hη₂).eventually_le_const
      (show 0 < theta K / (128 * B * (a + 2 : ℕ)) by positivity)).and
    ((tendsto_lg.eventually_ge_atTop N₀).and
    ((hcast.eventually_ge_atTop (16 * C)).and
      (hpow.eventually_ge_atTop (4 * (4 + |Real.log (2 * (8 * c))|) + 1)))))))))))))).exists
  simp only [Function.comp_apply] at e₄ e₁₂
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  set P : ℝ := (k : ℝ) ^ η with hP
  have hP₀ : 0 < P := by positivity
  have hD₁ : 0 < D := lt_of_lt_of_le hD₀ ((le_max_left _ _).trans hDD)
  -- The length `D` and its sum.
  have hΦ₁ : 1 ≤ crossing K D := hD₂.trans (crossing_mono hK ((le_max_right _ _).trans hDD))
  -- The number of scales in the stretch.
  obtain ⟨q, hq⟩ : ∃ q, q = (a + 2) * lg k := ⟨_, rfl⟩
  have hlgq : lg k ≤ q := by
    rw [hq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hq₁ : 1 ≤ q := (Nat.succ_pos _).trans_le hlgq
  have hqP : 36 * (q : ℝ) ≤ P := by
    rw [div_le_div_iff₀ hP₀ (by positivity), one_mul] at e₂
    rw [hq]
    push_cast at e₂ ⊢
    linarith
  obtain ⟨p, t, g, hp₁, hΦp, hpt, hg, hgP, hgq⟩ := exists_count hD₁ hΦ₁ hc hDk hqP e₁₂
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_scale K (s₀ := 4 + t + q) hq₁ hgq (by omega)
  -- The windows.
  have h2q : ((k : ℝ) + 1) ^ (a + 2) ≤ 2 ^ q := by
    rw [hq, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact_mod_cast lt_two_pow_lg k
  have h2q' : ((k : ℝ) + 1) ^ 2 ≤ 2 ^ q := (pow_le_pow_right₀ hk₁ (by omega)).trans h2q
  have hkk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
  have hDr {r : ℕ} (hr : s - 2 ≤ r) :
      D * (p : ℝ) ^ 3 * ((k : ℝ) + 1) ^ (a + 2) ≤ 2 ^ (r - 2) := by
    have h₁ : D * (p : ℝ) ^ 3 ≤ 2 ^ t := by exact_mod_cast hpt
    calc _ ≤ (2 : ℝ) ^ t * 2 ^ q := mul_le_mul h₁ h2q (by positivity) (by positivity)
      _ = 2 ^ (t + q) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  have hwin {r i : ℕ} (hr : s - 2 ≤ r) (hrk : r ≤ k) (hir : i + q ≤ r + 2) :
      (lineLaw K).real (LargeAt (2 ^ i) \ Rich (2 ^ r) (2 ^ i) 0) ≤ E / ((k : ℝ) + 1) ^ 2 :=
    real_sdiff_le_of_stretch hK hC hC₀ ((le_max_left _ _).trans hDD) hD₁ hp₁ hΦp hΛ hl (by omega)
      hrk hir h2q (e₁₁.trans (hkk.trans h2q')) (hDr hr)
  have hϑ : theta K / 2 ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)) := by
    have h₁ := le_richness_add K (2 ^ (s - 2)) (2 ^ (s - q))
    have h₂ := hwin (r := s - 2) (i := s - q) le_rfl (by omega) (by omega)
    have h₃ : E / ((k : ℝ) + 1) ^ 2 ≤ theta K / 2 := by
      rw [div_le_iff₀ hθ] at e₅
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have := mul_le_mul_of_nonneg_left hkk hθ.le
      linarith
    linarith
  have hg₀ : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hmeager : meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) ≤
      (10 + E) * (q / g) := by
    have h₁ := hwin (r := s + 5 * q) (i := s + 4 * q) (by omega) (by omega) (by omega)
    have h₂ : E / ((k : ℝ) + 1) ^ 2 ≤ E * (q / g) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hE₀.le
      refine (one_div_le_one_div_of_le hg₀ (le_trans ?_ hkk)).trans
        (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hq₁) hg₀.le)
      exact Nat.cast_le.mpr (by omega)
    linarith [meager_le_of_scale K s q]
  obtain ⟨H, hrough, haway⟩ := one_stretch hθ c₁ c₂ c₃ c₄ c₅ c₆ hε.le c₇ hd₀ hq₁ (by omega)
    (by omega) (by omega) (by omega) h2q' (by omega)
    (e₄.trans (Nat.cast_le.mpr (by omega))) e₆ e₇ e₈ hϑ hmeager
  refine ⟨2 ^ (s + 6 * q + 1) + 2 * 2 ^ (s + 6 * q), ?_, ?_⟩
  · have h₁ : s + 6 * q + 1 < 2 ^ (s + 6 * q + 1) := Nat.lt_two_pow_self
    omega
  · refine le_trans (by linarith [theta_le_one K]) (H.le_real_cluster hθ hϑ ?_ ?_)
    · exact haway.trans (growth_mul_le hB₀ hε.le hη hη₁ hgrow (by omega) (by omega) hq hgP e₉)
    · refine hrough.trans ?_
      have h₁ : (2 : ℝ) ≤ k := by exact_mod_cast e₁
      have h₂ : (3 : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

/-! ### The hypothesis along the powers of two -/

theorem crossing_smul (J : ℕ → ℝ≥0) (β : ℝ≥0) (N : ℕ) :
    crossing (β • J) N = β * crossing J N := by
  rw [crossing, crossing, ← _root_.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem longPart_smul (J : ℕ → ℝ≥0) (β : ℝ≥0) (D N : ℕ) :
    longPart (β • J) D N = β * longPart J D N := by
  rw [longPart, longPart, ← _root_.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_ite, mul_zero]
  congr 1
  ring

/-- The lengths `D` can be taken as large as we like. -/
theorem frequently_stretch {J : ℕ → ℝ≥0} (hJ : Summable J) {C ε : ℝ} (hε : 0 < ε)
    (h : GoodStretches J C ε) (β : ℝ≥0) : ∃ (a : ℕ) (c η : ℝ), 0 < c ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ D₁ : ℕ, ∃ᶠ k : ℕ in atTop, ∃ D, D₁ ≤ D ∧
        longPart (β • J) D (2 ^ k) ≤ β * ((k : ℝ) + 1) ^ a ∧
        D * crossing (β • J) D ^ 3 * Real.exp ((k : ℝ) ^ η) ≤ c * 2 ^ k := by
  have hK : Summable (β • J) := hJ.const_smul β
  set δ := min ε (1 / 2) with hδ
  have hδ₀ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨⌈C⌉₊, 2 * (β : ℝ) ^ 3 + 2, δ / 2, by positivity, by positivity, by linarith, fun D₁ ↦ ?_⟩
  refine tendsto_log_two.frequently ((Filter.Frequently.and_eventually h
    ((eventually_ge_atTop 16).and
    (eventually_mul_exp_le (c := D₁ * crossing (β • J) D₁ ^ 3)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (crossing_nonneg _ _) 3))))).mono
        fun N ⟨⟨D, _, _, hl, hN⟩, hN₁₆, hND⟩ ↦ ?_)
  set k := Nat.log 2 N with hk
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk₄ : 4 ≤ k := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hk₄' : (4 : ℝ) ≤ k := by exact_mod_cast hk₄
  have h₁ : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h₂ : (N : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂' : (N : ℝ) ≤ 2 * 2 ^ k := h₂.trans_eq (by ring)
  have hlog₁ : (k : ℝ) / 2 ≤ Real.log N := by
    have h₃ : ((2 : ℝ) ^ k) ≤ N := by exact_mod_cast h₁
    have h₄ := Real.log_le_log (by positivity) h₃
    rw [Real.log_pow] at h₄
    nlinarith [Real.log_two_gt_d9]
  have hlog₂ : Real.log N ≤ (k : ℝ) + 1 := by
    have h₄ := Real.log_le_log hN₀ h₂
    rw [Real.log_pow] at h₄
    push_cast at h₄
    nlinarith [Real.log_two_lt_d9]
  have hlog : 1 ≤ Real.log N := by linarith
  -- The exponential factor.
  have hexp : (k : ℝ) ^ (δ / 2) ≤ Real.log N ^ δ := by
    calc (k : ℝ) ^ (δ / 2) ≤ (((k : ℝ) / 2) ^ (2 : ℝ)) ^ (δ / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [Real.rpow_two]
          nlinarith
      _ = ((k : ℝ) / 2) ^ δ := by
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ two_ne_zero]
      _ ≤ Real.log N ^ δ := Real.rpow_le_rpow (by positivity) hlog₁ hδ₀.le
  have hexp₁ : Real.exp ((k : ℝ) ^ (δ / 2)) ≤ Real.exp (Real.log N ^ ε) :=
    Real.exp_le_exp.mpr (hexp.trans (Real.rpow_le_rpow_of_exponent_le hlog (min_le_left _ _)))
  have hexp₂ : Real.exp ((k : ℝ) ^ (δ / 2)) ≤ Real.exp (Real.log N ^ (1 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (hexp.trans (Real.rpow_le_rpow_of_exponent_le hlog hδ₁))
  -- The long couplings.
  have hlong : longPart (β • J) D (2 ^ k) ≤ β * ((k : ℝ) + 1) ^ ⌈C⌉₊ := by
    refine (longPart_mono hK D h₁).trans ?_
    rw [longPart_smul]
    refine mul_le_mul_of_nonneg_left ?_ β.2
    calc longPart J D N ≤ Real.log N ^ C := hl
      _ ≤ Real.log N ^ (⌈C⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil C)
      _ = Real.log N ^ ⌈C⌉₊ := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (by linarith) hlog₂ _
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rcases le_total D₁ D with hD | hD
  · refine ⟨D, hD, hlong, ?_⟩
    rw [crossing_smul]
    have h₃ : 0 ≤ (D : ℝ) * crossing J D ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (crossing_nonneg _ _) 3)
    calc (D : ℝ) * (β * crossing J D) ^ 3 * Real.exp ((k : ℝ) ^ (δ / 2))
        = (β : ℝ) ^ 3 * (D * crossing J D ^ 3 * Real.exp ((k : ℝ) ^ (δ / 2))) := by ring
      _ ≤ (β : ℝ) ^ 3 * (2 * 2 ^ k) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (hN.trans h₂')) (pow_nonneg β.2 3)
          exact mul_le_mul_of_nonneg_left hexp₁ h₃
      _ ≤ _ := by linarith
  · refine ⟨D₁, le_rfl, (longPart_anti hK _ hD).trans hlong, ?_⟩
    have h₃ : 0 ≤ (D₁ : ℝ) * crossing (β • J) D₁ ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (crossing_nonneg _ _) 3)
    refine ((mul_le_mul_of_nonneg_left hexp₂ h₃).trans (hND.trans h₂')).trans ?_
    have h₄ : 0 ≤ (β : ℝ) ^ 3 * 2 ^ k := mul_nonneg (pow_nonneg β.2 3) h2k.le
    linarith

end Travel

variable {J : ℕ → ℝ≥0}

/-! ### Percolation below, and the critical point -/

/-- **Percolation below.** Let `J` be summable with `d² J d → ∞` and with good stretches. If there
is an infinite cluster at `β J`, then also at `β' J` for some `β' < β`. -/
theorem exists_lt_theta_pos_of_goodStretches (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C ε : ℝ} (hε : 0 < ε)
    (h : GoodStretches J C ε) {β : ℝ≥0} (hθ : 0 < theta (β • J)) :
    ∃ β' < β, 0 < theta (β' • J) := by
  have hβ : 0 < β := Criterion.pos_of_theta_pos hθ
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨a, c, η, hc, hη, hη₁, hfreq⟩ := Travel.frequently_stretch hJ hε h β
  have hdense : DenseBlocks (β • J) := by
    refine Travel.denseBlocks_of_stretch (hJ.const_smul β) ?_ hθ β.2 hc hη hη₁ hfreq
    refine (hheavy.const_mul_atTop hβ').congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  obtain ⟨r, hr, hrβ, hpos⟩ := exists_lt_theta_pos hJ hheavy hβ' (by rwa [Real.toNNReal_coe])
  refine ⟨r.toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr]
    exact hrβ
  · rwa [theta_smul hJ, Real.coe_toNNReal r hr]

/-- **No infinite cluster at the critical point**, if `J` is summable with `d² J d → ∞` and with
good stretches. -/
theorem theta_critical_eq_zero_of_goodStretches (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C ε : ℝ} (hε : 0 < ε)
    (h : GoodStretches J C ε) : (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  by_contra hne
  have hc := (critical_pos_of_heavy hJ hheavy).1
  have hθ : 0 < theta ((kernel J hJ).critical.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal _ hc.le]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨β, hβ, hpos⟩ := exists_lt_theta_pos_of_goodStretches hJ hheavy hε h hθ
  rw [theta_smul hJ] at hpos
  have hlt : (β : ℝ) < (kernel J hJ).critical := by
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hc.le] at hβ
  exact absurd ((kernel J hJ).critical_le β.2 hpos) hlt.not_ge

/-- The density is continuous at the critical point. -/
theorem continuousAt_theta_critical_of_goodStretches (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C ε : ℝ} (hε : 0 < ε)
    (h : GoodStretches J C ε) : ContinuousAt (kernel J hJ).theta (kernel J hJ).critical :=
  continuousAt_theta_critical hJ (critical_pos_of_heavy hJ hheavy).1
    (theta_critical_eq_zero_of_goodStretches hJ hheavy hε h)

end StatMech.Excess
