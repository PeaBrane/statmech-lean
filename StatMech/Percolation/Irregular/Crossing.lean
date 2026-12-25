module

public import StatMech.Percolation.Irregular.Choice
public import StatMech.Percolation.HeavierKernels.LayerMain
public import StatMech.Percolation.PowersOfTwo.Criterion
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# No percolation at the critical point for couplings with small sums

Let `J` be summable with `d² J d → ∞`, without any regularity, and let `Φ(N) = ∑ d, min d N * J d`
be at most `(log N) ^ C` for arbitrarily large `N`. Then there is no infinite cluster at the
critical point (`theta_critical_eq_zero_of_crossing_le`), and the density is continuous there. If
there is an infinite cluster at `β J`, then long intervals have clusters of positive density
(`denseBlocks_of_crossing_le`), and so there is an infinite cluster below `β`.

* `one_scale`: a scale at which few points have a cluster of intermediate size, and the bound for
  the mean loss of the largest blocks at this scale.
* `GoodStretches`: the condition for general couplings, which holds here with `D = 1`
  (`goodStretches_of_crossing_le`).

This is the case `D = 1` of Theorem 1.2 of Y. R. Pei, *Continuity for one-dimensional percolation
with irregular couplings heavier than the inverse square*,
<https://doi.org/10.5281/zenodo.25610510>. In the paper the lower bound for `d² K d` grows with the
scale. Here it is a constant that is large enough for the density of the infinite cluster and `C`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

namespace Chain
open ScaleSelection (Big)
open Jump (crossing_mono crossing_nonneg)

variable {K : ℕ → ℝ≥0}

/-- **One scale.** The hypotheses on `β`, `μ` and `ε` hold for suitable constants, and those on `k`
for infinitely many `k`. -/
theorem one_scale (hK : Summable K) {Λ μ ε : ℝ} {β : ℝ≥0} {a k d₀ : ℕ} (hθ : 0 < theta K)
    (hΦ : crossing K (2 ^ k) ≤ Λ * ((k : ℝ) + 1) ^ a)
    (c₁ : 64 * Joining.cutoff (theta K / 50) ^ 2 ≤ β)
    (c₂ : 128 * Joining.cutoff (theta K / 50) * Real.exp (Joining.cutoff (theta K / 50)) ≤
      β * (theta K / 50))
    (c₃ : 3 * Real.exp (-((theta K / 50) ^ 2 / 16 * β)) ≤ 1 / 2) (c₄ : 0 < μ) (c₅ : 1 ≤ β)
    (c₆ : 1 ≤ β * μ) (hε : 0 ≤ ε)
    (c₇ : 4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-((theta K / 50) ^ 2 / 16 * β)) ≤
      ε * (Joining.defect (theta K / 50) * (24 * (theta K / 50))))
    (hd₀ : ∀ d : ℕ, d₀ ≤ d → 4 / 3 * (β : ℝ) ≤ (d : ℝ) ^ 2 * K d) (e₁ : 2 ≤ k)
    (e₂ : 40 * ((a + 2) * lg k) ≤ k) (e₃ : 4 * d₀ ≤ k) (e₄ : 4 * (β : ℝ) ≤ k)
    (e₅ : 16 * Λ ≤ theta K * k) (e₆ : 32 / (theta K / 50) ^ 2 ≤ k) (e₇ : 8 / μ ^ 2 ≤ k)
    (e₈ : 16 * ((k : ℝ) + 3) * 2 ^ k * Real.exp (-((theta K / 200) ^ 2 * (k + 1) ^ 2)) ≤
      1 / ((k : ℝ) + 1) ^ 2) :
    ∃ s q, k ≤ 4 * s ∧ q = (a + 2) * lg k ∧ Scale K β (theta K / 50) μ ε s q ∧
      theta K / 2 ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)) ∧
      rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q ≤ 1 / ((k : ℝ) + 1) ^ 2 ∧
      away K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 6 * q)) (2 ^ (s + 6 * q + 1)) ≤
        (1 + ε) ^ (5 * q) * ((8 / theta K * (576 + 16 * Λ) + 11) * (q / k)) := by
  set θ := theta K with hθdef
  obtain ⟨q, hq⟩ : ∃ q, q = (a + 2) * lg k := ⟨_, rfl⟩
  rw [← hq] at e₂
  have hq₁ : 1 ≤ q := by
    rw [hq]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  -- The scale.
  obtain ⟨s', hs₁, hs₂, -, hs₃⟩ := ScaleSelection.exists_scale hK e₁
    (X := deficit K (2 ^ k) + 1) (t := 1) (u := 5 * q) (by linarith [deficit_nonneg hK (2 ^ k)])
    (by linarith) one_pos (by omega) (4 * q)
  obtain ⟨s, rfl⟩ : ∃ s, s' = s + 8 * q := ⟨s' - 8 * q, by omega⟩
  rw [show s + 8 * q - 4 * q - 5 * q = s - q by omega,
    show s + 8 * q - 4 * q = s + 4 * q by omega] at hs₃
  have hks : k ≤ 4 * s := by omega
  have hks' : (k : ℝ) ≤ 4 * s := by exact_mod_cast hks
  have hs2 : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  -- The powers of two.
  have h2q : ((k : ℝ) + 1) ^ (a + 2) ≤ 2 ^ q := by
    rw [hq, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact_mod_cast lt_two_pow_lg k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h2q' : ((k : ℝ) + 1) ^ 2 ≤ 2 ^ q :=
    (pow_le_pow_right₀ hk1 (by omega)).trans h2q
  have hkk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((crossing_nonneg K _).trans hΦ) (by positivity)
  have hΦq : crossing K (2 ^ k) / 2 ^ q ≤ Λ / ((k : ℝ) + 1) ^ 2 := by
    calc crossing K (2 ^ k) / 2 ^ q ≤ Λ * ((k : ℝ) + 1) ^ a / ((k : ℝ) + 1) ^ (a + 2) :=
          div_le_div₀ (by positivity) hΦ (by positivity) h2q
      _ = Λ / ((k : ℝ) + 1) ^ 2 := by
          rw [pow_add]
          field_simp
  -- The density of the rich points.
  have hϑ : θ / 2 ≤ richness K (2 ^ (s - 2)) (2 ^ (s - q)) := by
    refine le_trans ?_ (le_richness hK (q := q) (k := k) (by omega) (by omega) (by omega))
    have h₁ : Λ / ((k : ℝ) + 1) ^ 2 ≤ θ / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hrough : rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
    (rough_le hθ hϑ hq₁ hs₂ h2q').trans e₈
  have H : Scale K β (θ / 50) μ ε s q := {
    one_le := hq₁
    add_le := by omega
    τ_pos := by positivity
    τ_le := by linarith
    short := by
      rw [div_le_iff₀ (by positivity)] at e₆
      have : 32 ≤ 2 ^ q * (θ / 50) ^ 2 :=
        e₆.trans (mul_le_mul_of_nonneg_right (hkk.trans h2q') (sq_nonneg _))
      linarith
    large := c₁
    large' := c₂
    decay := c₃
    μ_pos := c₄
    short' := by
      rw [div_le_iff₀ (by positivity)] at e₇
      have : 8 ≤ 2 ^ q * μ ^ 2 :=
        e₇.trans (mul_le_mul_of_nonneg_right (hkk.trans h2q') (sq_nonneg _))
      linarith
    one_le_β := c₅
    one_le_mul := c₆
    β_le := by linarith
    heavy := fun d hd ↦ by
      have h₁ : s < d := Nat.lt_two_pow_self.trans_le hd
      have h₂ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (by positivity), mul_comm (K d : ℝ)]
      exact hd₀ d (by omega)
    ε_nonneg := hε
    gain := c₇ }
  refine ⟨s, q, hks, hq, H, hϑ, hrough, H.away_le.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  -- All the terms are at most a multiple of `q / k`.
  set z : ℝ := q / k with hz
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq₁
  have hk2 : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / k := one_div_le_one_div_of_le hk₀ hkk
  have hkz : 1 / (k : ℝ) ≤ z := div_le_div_of_nonneg_right hq' hk₀.le
  have hz₀ : 0 ≤ z := by positivity
  have h₁ : 1 / (2 : ℝ) ^ q ≤ 1 / ((k : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le (by positivity) h2q'
  have h₂ : 1 / (2 : ℝ) ^ q ≤ z := h₁.trans (hk2.trans hkz)
  have h₃ : crossing K (2 ^ k) / 2 ^ q ≤ Λ * z := by
    refine hΦq.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hk2.trans hkz) hΛ
  have h₄ : meager K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q)) ≤
      20 * z + 2 * (Λ * z) := by
    refine (meager_le hK (k := k) (by omega)).trans (add_le_add (hs₃.trans_eq ?_) (by linarith))
    rw [hz]
    push_cast
    ring
  have h₅ : Scale.base K s q ≤ 8 / θ * ((576 + 16 * Λ) * z) + z := by
    unfold Scale.base
    refine add_le_add ?_ (hrough.trans (hk2.trans hkz))
    have h₆ : 4 / richness K (2 ^ (s - 2)) (2 ^ (s - q)) ≤ 8 / θ := by
      rw [div_le_div_iff₀ (by linarith) hθ]
      linarith
    refine mul_le_mul h₆ ?_ ?_ (by positivity)
    · rw [div_eq_mul_one_div]
      linarith
    · have := meager_nonneg K (2 ^ (s - 2)) (2 ^ (s - q)) (2 ^ (s + 5 * q)) (2 ^ (s + 4 * q))
      positivity
  have h₆ : 5 * (q : ℝ) * (rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q) ≤
      10 * z := by
    have h₇ : (1 / 2 : ℝ) ^ q = 1 / 2 ^ q := by rw [div_pow, one_pow]
    have h₈ : rough (richness K (2 ^ (s - 2)) (2 ^ (s - q))) s q + (1 / 2) ^ q ≤ 2 * (1 / k) := by
      rw [h₇]
      linarith
    refine (mul_le_mul_of_nonneg_left h₈ (by positivity)).trans_eq ?_
    rw [hz]
    ring
  linear_combination h₅ + h₆

/-- The growth over all the levels. -/
theorem growth_le {ε : ℝ} {A k : ℕ} (hε : 0 ≤ ε) (h : (1 + ε) ^ (10 * A) ≤ 2) (hk : k ≠ 0) :
    (1 + ε) ^ (5 * (A * lg k)) ≤ √(2 * k) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc ((1 + ε) ^ (5 * (A * lg k))) ^ 2 = ((1 + ε) ^ (10 * A)) ^ lg k := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ 2 ^ lg k := pow_le_pow_left₀ (by positivity) h _
    _ ≤ 2 * k := by exact_mod_cast two_pow_lg_le hk

/-- **Dense blocks.** If there is an infinite cluster, then long intervals have clusters of positive
density. -/
theorem denseBlocks_of_crossing_le (hK : Summable K)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * K d) atTop atTop) (hθ : 0 < theta K) {Λ : ℝ}
    {a : ℕ} (h : ∃ᶠ k : ℕ in atTop, crossing K (2 ^ k) ≤ Λ * ((k : ℝ) + 1) ^ a) :
    DenseBlocks K := by
  have hθ₁ : theta K ≤ 1 := measureReal_le_one
  set ε : ℝ := Real.log 2 / (10 * (a + 2) : ℕ) with hεdef
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε : 0 < ε := by positivity
  have hgrow : (1 + ε) ^ (10 * (a + 2)) ≤ 2 := by
    calc (1 + ε) ^ (10 * (a + 2)) ≤ Real.exp ε ^ (10 * (a + 2)) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) _
      _ = 2 := by
          rw [← Real.exp_nat_mul, hεdef, mul_div_cancel₀ _ (by positivity),
            Real.exp_log two_pos]
  obtain ⟨β, μ, c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ :=
    exists_constants (show 0 < theta K / 50 by positivity) hε
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (4 / 3 * (β : ℝ)))
  set B := 8 / theta K * (576 + 16 * Λ) + 11 with hB
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim : Tendsto (fun k : ℕ ↦ √2 * B * (a + 2 : ℕ) * ((lg k : ℝ) / √k)) atTop (𝓝 0) := by
    simpa using tendsto_lg_div_sqrt.const_mul (√2 * B * (a + 2 : ℕ))
  refine ⟨theta K / 16, by positivity, frequently_atTop.mpr fun N₀ ↦ ?_⟩
  obtain ⟨k, hΦ, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := (h.and_eventually
    ((eventually_ge_atTop 2).and
    ((tendsto_lg_div_sqrt.eventually_le_const
      (show (0 : ℝ) < 1 / (40 * (a + 2) : ℕ) by positivity)).and
    ((eventually_ge_atTop (4 * d₀)).and ((hcast.eventually_ge_atTop (4 * (β : ℝ))).and
    ((hcast.eventually_ge_atTop (16 * Λ / theta K)).and
    ((hcast.eventually_ge_atTop (32 / (theta K / 50) ^ 2)).and
    ((hcast.eventually_ge_atTop (8 / μ ^ 2)).and
    ((eventually_rough_le (show 0 < (theta K / 200) ^ 2 by positivity)).and
    ((hlim.eventually_le_const (show 0 < theta K / 32 by positivity)).and
      (eventually_ge_atTop (4 * N₀)))))))))))).exists
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk₀
  have hsq : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk₀.le
  have e₂' : 40 * ((a + 2) * lg k) ≤ k := by
    rw [div_le_div_iff₀ hsqrt (by positivity), one_mul] at e₂
    have h₁ : √(k : ℝ) ≤ k := by
      have : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (by omega))
      nlinarith
    have h₂ : ((40 * ((a + 2) * lg k) : ℕ) : ℝ) ≤ k := by
      push_cast at e₂ ⊢
      linarith
    exact_mod_cast h₂
  obtain ⟨s, q, hs, hq, H, hϑ, hrough, haway⟩ := one_scale hK hθ hΦ c₁ c₂ c₃ c₄ c₅ c₆ hε.le c₇ hd₀
    e₁ e₂' e₃ e₄ (by rw [div_le_iff₀ hθ] at e₅; linarith) e₆ e₇ e₈
  refine ⟨2 ^ (s + 6 * q + 1) + 2 * 2 ^ (s + 6 * q), ?_, ?_⟩
  · have h₁ : s + 6 * q + 1 < 2 ^ (s + 6 * q + 1) := Nat.lt_two_pow_self
    omega
  · refine le_trans (by linarith) (H.le_real_cluster hθ hϑ ?_ ?_)
    · refine haway.trans (le_trans ?_ e₉)
      have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((crossing_nonneg K _).trans hΦ) (by positivity)
      have hB₀ : 0 ≤ B := by positivity
      have h₁ : (1 + ε) ^ (5 * q) ≤ √2 * √k := by
        rw [hq, ← Real.sqrt_mul (by norm_num)]
        exact growth_le hε.le hgrow (by omega)
      refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
      have h₂ (x : ℝ) : √(k : ℝ) * (x / k) = x / √k := by
        rw [mul_div_assoc', div_eq_div_iff hk₀.ne' hsqrt.ne']
        linear_combination x * hsq
      rw [hq, show √2 * √(k : ℝ) * (B * (((a + 2) * lg k : ℕ) / k)) =
        √2 * B * (√(k : ℝ) * (((a + 2) * lg k : ℕ) / k)) by ring, h₂]
      push_cast
      ring
    · refine hrough.trans ?_
      have h₁ : (2 : ℝ) ≤ k := by exact_mod_cast e₁
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- The hypothesis along the powers of two. -/
theorem frequently_two_pow {J : ℕ → ℝ≥0} (hJ : Summable J) {C : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, crossing J N ≤ Real.log N ^ C) :
    ∃ a : ℕ, ∃ᶠ k : ℕ in atTop, crossing J (2 ^ k) ≤ ((k : ℝ) + 1) ^ a := by
  refine ⟨⌈C⌉₊, tendsto_log_two.frequently ((h.and_eventually (eventually_ge_atTop 3)).mono
    fun N ⟨hN, hN₃⟩ ↦ ?_)⟩
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h₁ : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN₀]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN₃
    linarith [Real.exp_one_lt_d9]
  have h₂ : Real.log N ≤ (Nat.log 2 N : ℝ) + 1 := by
    have h₃ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
    have h₄ := Real.log_le_log hN₀ h₃
    rw [Real.log_pow] at h₄
    push_cast at h₄
    have h₅ : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith [Real.log_two_lt_d9]
  calc crossing J (2 ^ Nat.log 2 N) ≤ crossing J N :=
        crossing_mono hJ (Nat.pow_log_le_self 2 (by omega))
    _ ≤ Real.log N ^ C := hN
    _ ≤ Real.log N ^ (⌈C⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil C)
    _ = Real.log N ^ ⌈C⌉₊ := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (by linarith) h₂ _

end Chain

open Chain

variable {J : ℕ → ℝ≥0}

/-! ### Percolation below, and the critical point -/

/-- **Percolation below.** Let `J` be summable with `d² J d → ∞`, and let `Φ(N) ≤ (log N)^C` for
arbitrarily large `N`. If there is an infinite cluster at `β J`, then also at `β' J` for some
`β' < β`. -/
theorem exists_lt_theta_pos_of_crossing_le (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, crossing J N ≤ Real.log N ^ C) {β : ℝ≥0} (hθ : 0 < theta (β • J)) :
    ∃ β' < β, 0 < theta (β' • J) := by
  have hβ : 0 < β := Criterion.pos_of_theta_pos hθ
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨a, ha⟩ := frequently_two_pow hJ h
  have hcross (N : ℕ) : crossing (β • J) N = β * crossing J N := by
    rw [crossing, crossing, ← _root_.tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hdense : DenseBlocks (β • J) := by
    refine denseBlocks_of_crossing_le (hJ.const_smul β) ?_ hθ (Λ := β) (a := a)
      (ha.mono fun k hk ↦ ?_)
    · refine (hheavy.const_mul_atTop hβ').congr fun d ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      ring
    · rw [hcross]
      exact mul_le_mul_of_nonneg_left hk hβ'.le
  obtain ⟨r, hr, hrβ, hpos⟩ := exists_lt_theta_pos hJ hheavy hβ' (by rwa [Real.toNNReal_coe])
  refine ⟨r.toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr]
    exact hrβ
  · rwa [theta_smul hJ, Real.coe_toNNReal r hr]

/-- **No infinite cluster at the critical point**, if `J` is summable with `d² J d → ∞` and
`Φ(N) ≤ (log N)^C` for arbitrarily large `N`. -/
theorem theta_critical_eq_zero_of_crossing_le (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, crossing J N ≤ Real.log N ^ C) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  by_contra hne
  have hc := (critical_pos_of_heavy hJ hheavy).1
  have hθ : 0 < theta ((kernel J hJ).critical.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal _ hc.le]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨β, hβ, hpos⟩ := exists_lt_theta_pos_of_crossing_le hJ hheavy h hθ
  rw [theta_smul hJ] at hpos
  have hlt : (β : ℝ) < (kernel J hJ).critical := by
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hc.le] at hβ
  exact absurd ((kernel J hJ).critical_le β.2 hpos) hlt.not_ge

/-- The density is continuous at the critical point. -/
theorem continuousAt_theta_critical_of_crossing_le (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {C : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, crossing J N ≤ Real.log N ^ C) :
    ContinuousAt (kernel J hJ).theta (kernel J hJ).critical :=
  continuousAt_theta_critical hJ (critical_pos_of_heavy hJ hheavy).1
    (theta_critical_eq_zero_of_crossing_le hJ hheavy h)

/-! ### The condition for general couplings -/

namespace Chain

/-- The couplings at distances above `1` contribute at most `Φ(N)`. -/
theorem tsum_tail_le (hJ : Summable J) (N : ℕ) :
    ∑' d : ℕ, (if 1 < d then ((min d N : ℕ) : ℝ) * J d else 0) ≤ crossing J N := by
  have hterm (d : ℕ) : (if 1 < d + 1 then ((min (d + 1) N : ℕ) : ℝ) * J (d + 1) else 0) ≤
      (min (d + 1) N : ℕ) * (J (d + 1) : ℝ) := by
    split_ifs
    · exact le_rfl
    · positivity
  have h₀ (d : ℕ) : 0 ≤ if 1 < d + 1 then ((min (d + 1) N : ℕ) : ℝ) * J (d + 1) else 0 := by
    split_ifs <;> positivity
  have hs := summable_min hJ N
  have hs' := hs.of_nonneg_of_le h₀ hterm
  rw [((summable_nat_add_iff (f := fun d : ℕ ↦
    if 1 < d then ((min d N : ℕ) : ℝ) * J d else 0) 1).mp hs').tsum_eq_zero_add,
    ite_eq_right (by norm_num), zero_add]
  exact hs'.tsum_le_tsum hterm hs

theorem eventually_mul_exp_le {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ N : ℕ in atTop,
    c * Real.exp (Real.log N ^ (1 / 2 : ℝ)) ≤ N := by
  have hlim : Tendsto (fun N : ℕ ↦ Real.exp (Real.log N / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
  filter_upwards [hlim.eventually_ge_atTop (c * Real.exp (1 / 2)), eventually_gt_atTop 0]
    with N hN hN₀
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h₁ : Real.log N ^ (1 / 2 : ℝ) ≤ 1 / 2 + Real.log N / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h₂ := Real.sq_sqrt hlog
    have h₃ := sq_nonneg (√(Real.log N) - 1)
    linarith
  calc c * Real.exp (Real.log N ^ (1 / 2 : ℝ)) ≤ c * Real.exp (1 / 2 + Real.log N / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hc
    _ = c * Real.exp (1 / 2) * Real.exp (Real.log N / 2) := by rw [Real.exp_add, mul_assoc]
    _ ≤ Real.exp (Real.log N / 2) * Real.exp (Real.log N / 2) :=
        mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ = N := by rw [← Real.exp_add, add_halves, Real.exp_log (Nat.cast_pos.mpr hN₀)]

end Chain

/-- The hypothesis of the criterion, besides `d² J d → ∞`. For arbitrarily large `N` there is a
`D < N` such that the couplings at distances above `D` contribute at most `(log N)^C` to `Φ(N)`, and
`N ≥ D Φ(D)³ exp ((log N)^ε)`. -/
def GoodStretches (J : ℕ → ℝ≥0) (C ε : ℝ) : Prop :=
  ∃ᶠ N : ℕ in atTop, ∃ D : ℕ, 1 ≤ D ∧ D < N ∧
    ∑' d : ℕ, (if D < d then ((min d N : ℕ) : ℝ) * J d else 0) ≤ Real.log N ^ C ∧
    D * crossing J D ^ 3 * Real.exp (Real.log N ^ ε) ≤ N

/-- The case `D = 1`: it is enough that `Φ(N) ≤ (log N)^C` for arbitrarily large `N`. -/
theorem goodStretches_of_crossing_le (hJ : Summable J) {C : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, crossing J N ≤ Real.log N ^ C) :
    ∃ ε : ℝ, 0 < ε ∧ GoodStretches J C ε := by
  refine ⟨1 / 2, by norm_num, (h.and_eventually ((eventually_ge_atTop 2).and
    (eventually_mul_exp_le (pow_nonneg (Jump.crossing_nonneg J 1) 3)))).mono
      fun N ⟨hN, hN₂, hNc⟩ ↦ ⟨1, le_rfl, by omega, (tsum_tail_le hJ N).trans hN, ?_⟩⟩
  rwa [Nat.cast_one, one_mul]

end StatMech.Excess
