module

public import StatMech.Percolation.PowersOfTwo.LargeClusters
public import StatMech.Percolation.PowersOfTwo.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Percolation from one good block, for couplings at the powers of two

Open each pair `{x, y}` of integers independently with probability `1 - exp (-K |x - y|)`. Only the
rates at the powers of two are used. Suppose that in one block of `2^s` points a single cluster
contains most of the rich marked points with a probability close to one, and that `2^j K(2^j)` is at
least of the order of `(log j)^5` for `j ≥ s`. Then there is an infinite cluster.

* `theta_pos_of_block`: this statement, with all constants.
* `exists_theta_pos_of_log_pow`: if `2^j J(2^j) ≥ c (log j)^5` for all large `j`, then percolation
  occurs at the rates `β J` for some `β`.

These are Lemma 4.2 and Corollary 4.3 of Y. R. Pei, *Continuity at the threshold for one-dimensional
percolation with couplings at the powers of two*. A block of `2^(S + r)` points is made of `2^r`
blocks of `2^S` points, where `2^r` is at most of the order of `(log S)²`. The proof here uses
Chebyshev's inequality in place of Hoeffding's inequality, so the bounds have a smaller power of
`S`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Renorm

/-! ### The constants -/

theorem succ_sq_le (t : ℕ) : (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t <;> norm_num
    · rw [pow_succ 2 t]
      nlinarith

/-- `S² ≤ 4 k² 2^(S - s)` for `s ≤ k` and `S ≥ s`. -/
theorem sq_level_le {k s S : ℕ} (hs : 0 < k) (hsk : s ≤ k) (hS : s ≤ S) :
    S ^ 2 ≤ 4 * (k ^ 2 * 2 ^ (S - s)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [Nat.add_sub_cancel_left]
  have h₁ : s + t ≤ k * (t + 1) := by nlinarith
  calc (s + t) ^ 2 ≤ (k * (t + 1)) ^ 2 := Nat.pow_le_pow_left h₁ 2
    _ = k ^ 2 * (t + 1) ^ 2 := by ring
    _ ≤ k ^ 2 * (4 * 2 ^ t) := Nat.mul_le_mul_left _ (succ_sq_le t)
    _ = _ := by ring

namespace Base

variable (B : Base) {S : ℕ}

/-- The error in Chebyshev's inequality is of order `1 / S²`. -/
theorem few_le {k l : ℕ} (hS : B.s ≤ S) (hS₀ : 0 < S) (hk : 0 < k) (hsk : B.s ≤ k)
    (hR : B.R = 2 ^ l / 4) (hkl : k ^ 2 * 2 ^ l ≤ 4 * 2 ^ B.e) {θ₀ p : ℝ} (hθ : 0 < θ₀)
    (hp : θ₀ ^ 2 ≤ p) :
    4 * (4 * B.R + 1) / (p ^ 2 * #(B.pts S)) ≤ 128 * 2 ^ B.q / θ₀ ^ 4 / S ^ 2 := by
  have hm := B.le_card_pts hS
  have hmpos := B.card_pts_pos hS
  have h₁ : 4 * B.R + 1 ≤ 2 * 2 ^ l := by
    have := Nat.one_le_two_pow (n := l)
    omega
  have h₂ := sq_level_le hk hsk hS
  have he : 2 ^ B.e = 2 ^ B.q * 2 ^ (B.e - B.q) := by rw [← pow_add, Nat.add_sub_cancel' B.hq]
  -- the inequality `S² (4 R + 1) ≤ 32 2^q m`
  have h₃ : S ^ 2 * (4 * B.R + 1) ≤ 32 * 2 ^ B.q * #(B.pts S) := by
    calc S ^ 2 * (4 * B.R + 1) ≤ 4 * (k ^ 2 * 2 ^ (S - B.s)) * (2 * 2 ^ l) :=
          Nat.mul_le_mul h₂ h₁
      _ = 8 * 2 ^ (S - B.s) * (k ^ 2 * 2 ^ l) := by ring
      _ ≤ 8 * 2 ^ (S - B.s) * (4 * 2 ^ B.e) := Nat.mul_le_mul_left _ hkl
      _ = 32 * 2 ^ B.q * (2 ^ (S - B.s) * 2 ^ (B.e - B.q)) := by rw [he]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have h₄ : (S : ℝ) ^ 2 * (4 * B.R + 1) ≤ 32 * 2 ^ B.q * #(B.pts S) := by exact_mod_cast h₃
  have hp₀ : 0 < p := (by positivity : 0 < θ₀ ^ 2).trans_le hp
  have hp₂ : θ₀ ^ 4 ≤ p ^ 2 := by
    calc θ₀ ^ 4 = (θ₀ ^ 2) ^ 2 := by ring
      _ ≤ p ^ 2 := by gcongr
  have hm₀ : (0 : ℝ) < #(B.pts S) := Nat.cast_pos.mpr hmpos
  have hS₁ : (0 : ℝ) < S := Nat.cast_pos.mpr hS₀
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 4 * (4 * (B.R : ℝ) + 1) * (θ₀ ^ 4 * S ^ 2) = 4 * θ₀ ^ 4 * (S ^ 2 * (4 * B.R + 1)) := by ring
    _ ≤ 4 * p ^ 2 * (32 * 2 ^ B.q * #(B.pts S)) := by gcongr
    _ = _ := by ring

/-- The rate between two best clusters is of order `(log S)^5 / 2^r`. -/
theorem rate_ge {K : ℕ → ℝ≥0} {i r : ℕ} (hS : B.s ≤ S) (hS₀ : 0 < S) (hi : i < r)
    {c₀ θ₀ p : ℝ} (hc : 0 < c₀) (hp : θ₀ ^ 2 ≤ p) (hK : ∀ j ≥ B.s,
      c₀ * Real.log j ^ 5 ≤ 2 ^ j * K (2 ^ j) * (2 ^ B.e / 2 ^ B.s)) :
    θ₀ ^ 2 * c₀ / (4 * 2 ^ B.q) * Real.log S ^ 5 / 2 ^ r ≤
      K (2 ^ i * 2 ^ S) * (p / 4 * #(B.pts S)) := by
  have hd : 2 ^ i * 2 ^ S = 2 ^ (S + i) := by rw [pow_add, mul_comm]
  have hm : ((2 : ℝ) ^ S / 2 ^ B.s) * (2 ^ B.e / 2 ^ B.q) ≤ #(B.pts S) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (B.le_card_pts hS)
    push_cast at h
    rwa [pow_sub₀ _ two_ne_zero hS, pow_sub₀ _ two_ne_zero B.hq, ← div_eq_mul_inv,
      ← div_eq_mul_inv] at h
  have hS₁ : (1 : ℝ) ≤ S := by exact_mod_cast hS₀
  have hlog : Real.log S ^ 5 ≤ Real.log (S + i : ℕ) ^ 5 := by
    have h₀ : 0 ≤ Real.log S := Real.log_nonneg hS₁
    have h₁ : Real.log S ≤ Real.log (S + i : ℕ) :=
      Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.le_add_right _ _))
    gcongr
  have h₁ := (mul_le_mul_of_nonneg_left hlog hc.le).trans (hK (S + i) (by omega))
  have hi' : (2 : ℝ) ^ i ≤ 2 ^ r := pow_le_pow_right₀ one_le_two hi.le
  have hl₀ : 0 ≤ Real.log S ^ 5 := pow_nonneg (Real.log_nonneg hS₁) 5
  rw [hd]
  calc θ₀ ^ 2 * c₀ / (4 * 2 ^ B.q) * Real.log S ^ 5 / 2 ^ r
      ≤ θ₀ ^ 2 * c₀ / (4 * 2 ^ B.q) * Real.log S ^ 5 / 2 ^ i := by gcongr
    _ = θ₀ ^ 2 / (4 * 2 ^ B.q * 2 ^ i) * (c₀ * Real.log S ^ 5) := by field_simp
    _ ≤ p / (4 * 2 ^ B.q * 2 ^ i) * (2 ^ (S + i) * K (2 ^ (S + i)) * (2 ^ B.e / 2 ^ B.s)) := by
        have : 0 ≤ p := (sq_nonneg _).trans hp
        gcongr
    _ = K (2 ^ (S + i)) * (p / 4 * ((2 ^ S / 2 ^ B.s) * (2 ^ B.e / 2 ^ B.q))) := by
        rw [pow_add]
        field_simp
    _ ≤ _ := by
        have : 0 ≤ p := (sq_nonneg _).trans hp
        gcongr

end Base

/-- The start of the recursion: `y = (log k)^{-1/9}` is small, and `1 / √s ≤ y` for `s > k / 2`. -/
theorem eventually_start {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, k < 2 * s →
    1 / √(s : ℝ) ≤ Real.log k ^ (-(1 / 9) : ℝ) ∧ Real.log k ^ (-(1 / 9) : ℝ) ≤ ε ∧
      (Real.log k ^ (-(1 / 9) : ℝ)) ^ 3 = Real.log k ^ (-(1 / 3) : ℝ) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := ((tendsto_rpow_neg_atTop (y := 1 / 9) (by norm_num)).comp hlog).eventually
    (eventually_le_nhds hε)
  filter_upwards [h₁, hlog.eventually_ge_atTop 1, eventually_gt_atTop 0] with k h₁ h₂ h₃ s hs
  have hl₀ : 0 < Real.log k := by linarith
  refine ⟨?_, h₁, ?_⟩
  · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr h₃
    have hs' : (k : ℝ) / 2 ≤ s := by
      have : (k : ℝ) < 2 * s := by exact_mod_cast hs
      linarith
    have hls : Real.log k ≤ s := by
      have h := Real.log_le_sub_one_of_pos (half_pos hk)
      rw [Real.log_div hk.ne' two_ne_zero] at h
      linarith [Real.log_two_lt_d9]
    rw [Real.rpow_neg hl₀.le, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc Real.log k ^ (1 / 9 : ℝ) ≤ Real.log k ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h₂ (by norm_num)
      _ = √(Real.log k) := (Real.sqrt_eq_rpow _).symm
      _ ≤ √(s : ℝ) := Real.sqrt_le_sqrt hls
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hl₀.le]
    norm_num

end Renorm

open Renorm

/-! ## Lemma 4.2 -/

/-- **Percolation from one good block.** For `c₀, θ₀ > 0` and `Q = 2^q` there is a `k₀` with the
following property. Let `k ≥ k₀`, `k / 2 < s ≤ k`, `N = 2^s`, `L = 2^l` and `D = 2^e` with
`Q ≤ L ≤ D ≤ N` and `k² L ≤ 4 D`, and let the points at distance at most `L / 4` from
`V = {a + 1, …, a + D}` lie in `{1, …, N}`. Suppose that
* `2^j K(2^j) D / N ≥ c₀ (log j)^5` for all `j ≥ s`,
* `0` is rich with probability `ϑ ≥ θ₀`,
* with probability at least `1 - (log k)^{-1/3}` some cluster of `{1, …, N}` contains all but
  `ϑ² D / (256 Q)` of the rich multiples of `Q` in `V`.

Then there is an infinite cluster at the rates `K`. -/
theorem theta_pos_of_block {c₀ θ₀ : ℝ} (hc : 0 < c₀) (hθ : 0 < θ₀) (q : ℕ) :
    ∃ k₀ : ℕ, ∀ (K : ℕ → ℝ≥0) (k s l e a n : ℕ), k₀ ≤ k → k < 2 * s → s ≤ k →
      q ≤ l → l ≤ e → e ≤ s → k ^ 2 * 2 ^ l ≤ 4 * 2 ^ e →
      2 ^ l / 4 ≤ a → a + 2 ^ e + 2 ^ l / 4 ≤ 2 ^ s →
      (∀ j ≥ s, c₀ * Real.log j ^ 5 ≤ 2 ^ j * K (2 ^ j) * (2 ^ e / 2 ^ s)) →
      θ₀ ≤ (lineLaw K).real (Rich (2 ^ l / 4) n 0) →
      1 - Real.log k ^ (-(1 / 3) : ℝ) ≤ (lineLaw K).real {ω | ∃ t,
        (#(missed (2 ^ s) (2 ^ q) (2 ^ l / 4) n a (2 ^ e) ω t) : ℝ) ≤
          (lineLaw K).real (Rich (2 ^ l / 4) n 0) ^ 2 * 2 ^ e / (256 * 2 ^ q)} →
      0 < theta K := by
  set C := 128 * 2 ^ q / θ₀ ^ 4 with hC
  set c := θ₀ ^ 2 * c₀ / (4 * 2 ^ q) with hc'
  have hC₀ : 0 < C := by positivity
  have hc₀ : 0 < c := by positivity
  obtain ⟨S₀, y₀, hy₀, levels⟩ := exists_levels (δ₀ := θ₀ ^ 2 / 16) (by positivity) hC₀.le hc₀
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (eventually_start (ε := min y₀ (min 1 (θ₀ ^ 2 / 16 / 100))) (by positivity))
  refine ⟨max k₀ (2 * S₀), fun K k s l e a n hk hks hsk hql hle hes hkl hla hae hK hrich hd ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hk₀ k ((le_max_left _ _).trans hk) s hks
  set y := Real.log k ^ (-(1 / 9) : ℝ) with hy
  have hs₀ : 0 < s := by omega
  have hS₀ : S₀ ≤ s := by have := (le_max_right _ _).trans hk; omega
  have hy₁ : 0 < y := (by
    have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs₀ : (0 : ℝ) < s)
    positivity : 0 < 1 / √(s : ℝ)).trans_le h₁
  let B : Base := ⟨s, q, 2 ^ l / 4, n, a, e, hql.trans hle, hla, hae⟩
  set p := (lineLaw K).real (Rich (2 ^ l / 4) n 0) ^ 2 with hp
  have hpθ : θ₀ ^ 2 ≤ p := by
    rw [hp]
    gcongr
  have hp₀ : 0 < p := (by positivity : 0 < θ₀ ^ 2).trans_le hpθ
  have hm₀ : (0 : ℝ) < #(B.pts s) := Nat.cast_pos.mpr (B.card_pts_pos le_rfl)
  have hbase : (2 : ℝ) ^ e / 2 ^ q ≤ #(B.pts s) := by
    have h := (Nat.cast_le (α := ℝ)).mpr B.le_card_pts_base
    push_cast at h
    rwa [pow_sub₀ _ two_ne_zero (hql.trans hle), ← div_eq_mul_inv] at h
  -- the first block has a small loss
  have htail : B.tail K s (p / 16 / 16) ≤ y ^ 3 := by
    rw [h₃]
    set D := {ω : Config 1 | ∃ t, (#(missed (2 ^ s) (2 ^ q) (2 ^ l / 4) n a (2 ^ e) ω t) : ℝ) ≤
      p * 2 ^ e / (256 * 2 ^ q)}
    have hdisj : Disjoint D {ω | p / 16 / 16 * #(B.pts s) < B.loss s ω} := by
      refine Set.disjoint_left.mpr ?_
      rintro ω ⟨t, ht⟩ hω
      have h₄ : (B.loss s ω : ℝ) ≤ _ := (Nat.cast_le.mpr (B.loss_le_missed ω t)).trans ht
      have h₅ : p * 2 ^ e / (256 * 2 ^ q) ≤ p / 16 / 16 * #(B.pts s) := by
        calc p * 2 ^ e / (256 * 2 ^ q) = p / 16 / 16 * (2 ^ e / 2 ^ q) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      exact absurd (h₄.trans h₅) (not_le.mpr hω)
    have h₄ := measureReal_union (μ := lineLaw K) hdisj
      (B.local_exceeds le_rfl (p / 16 / 16)).measurableSet
    have h₅ := measureReal_le_one (μ := lineLaw K)
      (s := D ∪ {ω | p / 16 / 16 * #(B.pts s) < B.loss s ω})
    change (lineLaw K).real {ω | p / 16 / 16 * #(B.pts s) < B.loss s ω} ≤ _
    linarith
  have htail' : B.tail K s (p / 16) ≤ y ^ 3 := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    refine lt_of_le_of_lt ?_ (show p / 16 * #(B.pts s) < B.loss s ω from hω)
    have : 0 < p * #(B.pts s) := by positivity
    linarith
  have hmean := (B.mean_le K le_rfl (by positivity : 0 ≤ p / 16 / 16)).trans
    (add_le_add le_rfl htail)
  have hy₂ : y ≤ 1 := h₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy₃ : y ≤ θ₀ ^ 2 / 16 / 100 := h₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hy₄ : y ^ 3 ≤ y := pow_le_of_le_one hy₁.le hy₂ (by norm_num)
  -- the recursion
  have hspoil (S r : ℕ) (hS : s ≤ S) : (lineLaw K).real (B.Spoiled S r (p / 16)) ≤
      spoil C c S r (B.tail K S (p / 16)) := by
    refine B.real_spoiled_le K hS r _ fun i hi ↦ ?_
    have hdS : 2 ^ S ≤ 2 ^ i * 2 ^ S := Nat.le_mul_of_pos_left _ (by positivity)
    refine (B.real_apart_le K hS hdS hp hp₀).trans (add_le_add ?_ ?_)
    · exact B.few_le hS (by omega) (by omega) hsk rfl hkl hθ hpθ
    · exact Real.exp_le_exp.mpr (neg_le_neg (B.rate_ge hS (by omega) hi hc hpθ hK))
  have key := levels (p / 16) s y (fun S ↦ B.tail K S (p / 16)) (B.mean K) (by linarith) hS₀ h₁
    (h₂.trans (min_le_left _ _)) (fun S ↦ B.tail_nonneg K S _)
    (fun S r hS ↦ (B.mean_add_le K hS r _).trans (add_le_add le_rfl (hspoil S r hS)))
    (fun S r hS hr hm ↦ (B.tail_add_le K hS hr hm).trans (add_le_add (hspoil S r hS) le_rfl))
    htail' (by
      have : 8 / √(s : ℝ) = 8 * (1 / √(s : ℝ)) := by ring
      rw [this]
      linarith)
  -- large clusters at arbitrarily large levels
  refine theta_pos_of_clusters (κ := p / 4 * (2 ^ e / 2 ^ q / 2 ^ s)) (by positivity) fun N ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * C)
  obtain ⟨S, hS, hsS, hπ⟩ := key (max N (max M 1))
  have hS₁ : 1 ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have hfew : 4 * (4 * (B.R : ℝ) + 1) / (p ^ 2 * #(B.pts S)) ≤ 1 / 4 := by
    refine (B.few_le hsS (by omega) (by omega) hsk rfl hkl hθ hpθ).trans ?_
    have hSM : (M : ℝ) ≤ S :=
      Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hS))
    have hS₂ : (1 : ℝ) ≤ S := by exact_mod_cast hS₁
    change C / (S : ℝ) ^ 2 ≤ 1 / 4
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨S, (le_max_left _ _).trans hS, (B.half_le_real_cluster K hsS hp hp₀ hπ hfew).trans
    (measureReal_mono ?_)⟩
  rintro ω ⟨t, ht⟩
  refine ⟨t, le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α := ℝ)).mpr (B.le_card_pts hsS)) (by positivity : 0 ≤ p / 4))) ht⟩
  push_cast
  rw [pow_sub₀ _ two_ne_zero hsS, pow_sub₀ _ two_ne_zero B.hq]
  change _ = p / 4 * (2 ^ S * (2 ^ s)⁻¹ * (2 ^ e * (2 ^ q)⁻¹))
  field_simp

/-! ## Corollary 4.3 -/

namespace Renorm

/-- If all pairs `{x, x + d}` in a block are open, then the multiples of `d` are joined. -/
theorem joined_multiples {M d : ℕ} {ω : Config 1} (hd : 0 < d)
    (h : ∀ x < M, ω (bond d x) = true) : ∀ m, m * d + (d - 1) < M →
      Joined M ω (d - 1) (m * d + (d - 1))
  | 0, hm => by
    rw [zero_mul, zero_add] at hm ⊢
    exact Joined.refl hm
  | m + 1, hm => by
    have he : (m + 1) * d + (d - 1) = m * d + (d - 1) + d := by ring
    rw [he] at hm ⊢
    exact (joined_multiples hd h m (by omega)).trans
      (joined_of_open (Nat.lt_add_of_pos_right hd) hm (h _ (by omega)))

/-- With probability at least `1 - M exp (-K d)` a cluster of `{1, …, M}` contains all multiples
of `d`. -/
theorem real_missed_empty (K : ℕ → ℝ≥0) {M d : ℕ} (hd : 0 < d) (hM : d ≤ M) (R n a D : ℕ) :
    1 - M * Real.exp (-K d) ≤ (lineLaw K).real {ω | ∃ t, missed M d R n a D ω t = ∅} := by
  have hcover : (Set.univ : Set (Config 1)) ⊆ {ω | ∃ t, missed M d R n a D ω t = ∅} ∪
      ⋃ x ∈ range M, {ω | ω (bond d x) = false} := fun ω _ ↦ by
    by_cases h : ∀ x < M, ω (bond d x) = true
    · refine .inl ⟨⟨d - 1, by omega⟩, eq_empty_of_forall_notMem fun i hi ↦ ?_⟩
      obtain ⟨-, -, -, hdvd, -, hl⟩ := mem_filter.mp hi
      obtain ⟨m, hm⟩ := hdvd
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
      have hi' : (i : ℕ) = m * d + (d - 1) := by
        have : d * (m + 1) = m * d + d := by ring
        omega
      obtain ⟨_, _, hj⟩ := joined_multiples hd h m (hi' ▸ i.2)
      refine hl ?_
      convert hj
    · push Not at h
      obtain ⟨x, hx, hb⟩ := h
      exact .inr (Set.mem_biUnion (mem_range.mpr hx) (Bool.eq_false_of_not_eq_true hb))
  have hone (x : ℕ) : (lineLaw K).real {ω | ω (bond d x) = false} = Real.exp (-K d) := by
    have := real_all_closed K d {x}
    simpa using this
  have h := (measureReal_mono (μ := lineLaw K) hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  simp only [hone, sum_const, card_range, nsmul_eq_mul, probReal_univ] at h
  linarith

end Renorm

variable {J : ℕ → ℝ≥0}

/-- **The transition exists.** If `2^j J(2^j) ≥ c (log j)^5` for some `c > 0` and all large `j`,
then percolation occurs at some `β`, whatever the other couplings are. -/
theorem exists_theta_pos_of_log_pow (hJ : Summable J) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, c * Real.log j ^ 5 ≤ 2 ^ j * J (2 ^ j)) :
    ∃ β, 0 ≤ β ∧ 0 < (kernel J hJ).theta β := by
  obtain ⟨q, hq⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 2))
  have hq₂ : 2 ≤ q := (hq q le_rfl).2
  have hJq : 0 < (J (2 ^ q) : ℝ) := by
    have h₁ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq₂)
    have h₂ : 0 < 2 ^ q * (J (2 ^ q) : ℝ) :=
      (by positivity : 0 < c * Real.log q ^ 5).trans_le (hq q le_rfl).1
    exact pos_of_mul_pos_right h₂ (by positivity)
  obtain ⟨k₀, hk₀⟩ := theta_pos_of_block (c₀ := c / 4) (θ₀ := 1) (by positivity) one_pos q
  have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).eventually
    (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ q))
  obtain ⟨k, hk, hkk₀, hkq, hk3⟩ := (hpow.and ((eventually_ge_atTop k₀).and
    ((eventually_ge_atTop (q + 2)).and (eventually_ge_atTop 3)))).exists
  have hkpow : k ^ 2 * 2 ^ q ≤ 2 ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hk
    exact_mod_cast hk
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  set ε := Real.log k ^ (-(1 / 3) : ℝ) with hε
  have hε₀ : 0 < ε := Real.rpow_pos_of_pos hlog _
  -- `β` is so large that all pairs at distance `2^q` in `{1, …, 2^k}` are open
  obtain ⟨b, hb⟩ := exists_nat_ge (Real.log (2 ^ k / ε) / J (2 ^ q))
  set β : ℝ≥0 := b + 1 with hβ
  have hβ₁ : (1 : ℝ) ≤ β := by rw [hβ]; push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hexp : 2 ^ k * Real.exp (-(β * J (2 ^ q) : ℝ)) ≤ ε := by
    have h₁ : Real.log (2 ^ k / ε) ≤ β * J (2 ^ q) := by
      rw [div_le_iff₀ hJq] at hb
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hJq.le)
      rw [hβ]
      push_cast
      linarith
    have h₂ : 2 ^ k / ε ≤ Real.exp (β * J (2 ^ q)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k / ε)]
      exact Real.exp_le_exp.mpr h₁
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rwa [div_le_iff₀' hε₀] at h₂
  have hk4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hqk : 2 ^ q ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hquarter : (2 : ℝ) ^ (k - 2) / 2 ^ k = 1 / 4 := by
    have : (4 : ℝ) * 2 ^ (k - 2) = 2 ^ k := by exact_mod_cast hk4
    rw [← this]
    field_simp
  refine ⟨β, β.2, ?_⟩
  rw [← theta_smul hJ β]
  refine hk₀ (β • J) k k q (k - 2) (2 ^ (k - 2)) 1 hkk₀ (by omega) le_rfl le_rfl (by omega)
    (by omega) (by rwa [hk4]) (by omega) (by omega) (fun j hj ↦ ?_) ?_ ?_
  · have h₁ := (hq j (by omega)).1
    have h₂ : (0 : ℝ) ≤ 2 ^ j * J (2 ^ j) := by positivity
    have h₃ : 2 ^ j * (J (2 ^ j) : ℝ) ≤ β * (2 ^ j * J (2 ^ j)) := le_mul_of_one_le_left h₂ hβ₁
    rw [hquarter]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    linarith
  · have hrich : Rich (2 ^ q / 4) 1 0 = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      exact size_pos _ _ _
    rw [hrich, probReal_univ]
  · have h₁ := real_missed_empty (β • J) (M := 2 ^ k) (d := 2 ^ q) (by positivity) (by omega)
      (2 ^ q / 4) 1 (2 ^ (k - 2)) (2 ^ (k - 2))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] at h₁
    push_cast at h₁
    refine (by linarith : 1 - ε ≤ _).trans (h₁.trans (measureReal_mono ?_))
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht, card_empty, Nat.cast_zero]
    positivity

end StatMech.Excess
