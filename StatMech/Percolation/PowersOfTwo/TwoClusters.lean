module

public import StatMech.Percolation.PowersOfTwo.Separate
public import StatMech.Percolation.Excess.Line
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two large clusters on the line

Open each pair `{x, y}` of integers independently with probability `1 - exp (-K |x - y|)`. For
`d ≥ 1` let `p = 1 - exp (-K d)`. The probability that `0` and `d` lie in different clusters with at
least `n` points each is at most `11 / √(p n)`. Both clusters may be infinite, so with `n → ∞` the
points `0` and `d` are almost surely not in two different infinite clusters if `K d > 0`.

* `two_clusters_le`: the bound.
* `ae_connected_of_infinite`: the statement for infinite clusters.

For more general graphs, and if one of the two clusters is finite, such a bound is part of the
two-ghost inequality of T. Hutchcroft, *Power-law bounds for critical long-range percolation below
the upper-critical dimension*, Probab. Theory Related Fields 181 (2021), 533–570. The method goes
back to M. Aizenman, H. Kesten and C. M. Newman, Comm. Math. Phys. 111 (1987), 505–531. Here the
bound for a finite network is applied to the pairs at distance `d` in a long interval, and averaged
over the positions of the pair. No assumption on the other rates is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace TwoClusters

variable {K : ℕ → ℝ≥0} {d n N : ℕ}

/-! ### In an interval -/

/-- The ends of the pair `e` lie in different clusters of the interval with at least `n` points. -/
def Apart (n : ℕ) (ξ : IntervalEdge N → Bool) (e : IntervalEdge N) : Prop :=
  ¬(interval N).Linked (openBonds ξ) e.1.1 e.1.2 ∧
    n ≤ size (interval N) (openBonds ξ) e.1.1 ∧ n ≤ size (interval N) (openBonds ξ) e.1.2

theorem le_hit (hn : 0 < n) {s : ℕ} (hs : n ≤ s) : 63 / 100 ≤ hit (1 / n) s := by
  refine le_trans ?_ (hit_mono (by positivity) hs)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hit, one_div, inv_mul_cancel₀ hn']
  linarith [Real.exp_neg_one_lt_d9]

/-- The mean number of pairs at distance `d` between different large clusters of an interval. -/
theorem sum_apart_le (K : ℕ → ℝ≥0) (N : ℕ) (hn : 0 < n) (hp : 1 ≤ (openProb (K d) : ℝ) * n) :
    (∑ e : IntervalEdge N with separation e = d,
      bitMean (fun e ↦ rate K N e) fun ξ ↦ if Apart n ξ e then 1 else 0) *
        √((openProb (K d) : ℝ) * n) ≤ 11 * N := by
  set p := (openProb (K d) : ℝ) with hpdef
  set S := ∑ e : IntervalEdge N with separation e = d,
    bitMean (fun e ↦ rate K N e) fun ξ ↦ if Apart n ξ e then 1 else 0
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp₀ : 0 < p := pos_of_mul_pos_left (one_pos.trans_le hp) hn₀.le
  have hinj : Set.InjOn (interval N).src
      ((univ.filter fun e : IntervalEdge N ↦ separation e = d : Finset _) : Set _) ∧
      Set.InjOn (interval N).dst
        ((univ.filter fun e : IntervalEdge N ↦ separation e = d : Finset _) : Set _) := by
    constructor <;> intro e he e' he' h <;>
    · have h₁ : separation e = d := (mem_filter.mp he).2
      have h₂ : separation e' = d := (mem_filter.mp he').2
      have h₃ : (e.1.1 : ℕ) < e.1.2 := e.2
      have h₄ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
      have h₅ := congrArg Fin.val h
      simp only [interval] at h₅
      unfold separation at h₁ h₂
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have key := Separate.sum_separate_le (interval N) (κ := K d) (u := rate K N)
    (I := univ.filter fun e : IntervalEdge N ↦ separation e = d) (h := 1 / n)
    (fun e he ↦ congrArg K (mem_filter.mp he).2) hinj.1 hinj.2 (by positivity)
    (by rwa [div_le_iff₀ hn₀])
  have hS : (63 / 100) ^ 2 * S ≤ ∑ e : IntervalEdge N with separation e = d,
      bitMean (fun e ↦ rate K N e) fun ξ ↦ Separate.gap (interval N) (1 / n) (openBonds ξ) e := by
    rw [mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    rw [← bitMean_const_mul]
    refine bitMean_le (fun e ↦ (rate K N e).2) fun ξ ↦ ?_
    have hh : (0 : ℝ) ≤ 1 / n := by positivity
    unfold Separate.gap
    split_ifs with h₁ h₂ h₂
    · exact absurd h₂ h₁.1
    · rw [mul_one, sq]
      exact mul_le_mul (le_hit hn h₁.2.1) (le_hit hn h₁.2.2) (by norm_num) (hit_mem_Icc hh _).1
    · rw [mul_zero]
    · rw [mul_zero]
      exact mul_nonneg (hit_mem_Icc hh _).1 (hit_mem_Icc hh _).1
  have hsq : √(p * (1 / n)) * √(p * n) = p := by
    rw [← Real.sqrt_mul (by positivity), show p * (1 / n) * (p * n) = p ^ 2 by field_simp,
      Real.sqrt_sq hp₀.le]
  rw [Fintype.card_fin, ← hpdef] at key
  have h₁ : p * ((63 / 100) ^ 2 * S) * √(p * n) ≤ p * (4 * N) := by
    calc _ ≤ N * (4 * √(p * (1 / n))) * √(p * n) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hS hp₀.le).trans key)
            (Real.sqrt_nonneg _)
      _ = N * 4 * (√(p * (1 / n)) * √(p * n)) := by ring
      _ = _ := by rw [hsq]; ring
  have h₂ : (63 / 100) ^ 2 * (S * √(p * n)) ≤ 4 * N :=
    le_of_mul_le_mul_left (by linarith) hp₀
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-! ### Windows of the line -/

/-- A cluster in a window is part of the cluster in a larger window. -/
theorem size_see_le (ω : Config 1) {a b : ℤ} {k : ℕ} (hk : a = b + k) (h : k + n ≤ N) (x : Fin n) :
    size (interval n) (openBonds (see a n ω)) x ≤
      size (interval N) (openBonds (see b N ω)) (shift k h x) := by
  have hp : pull k h (see b N ω) = see a n ω := by
    funext e
    have hz (i : ℕ) : b + ((i + k : ℕ) : ℤ) = a + (i : ℤ) := by omega
    exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (hz _) (hz _))
  rw [← hp]
  exact size_pull k h _ x

/-- `0` and `d` are not connected, and their clusters inside `{-R, …, R + d}` have at least `n`
points. -/
def Window (d n R : ℕ) : Set (Config 1) :=
  {ω | ¬Connected ω 0 (point d) ∧
    n ≤ size (interval (2 * R + d + 1)) (openBonds (see (-R) (2 * R + d + 1) ω)) ⟨R, by omega⟩ ∧
    n ≤ size (interval (2 * R + d + 1)) (openBonds (see (-R) (2 * R + d + 1) ω))
      ⟨R + d, by omega⟩}

/-- The clusters of `0` and `d` in a window that contains `{-R, …, R + d}`. -/
theorem window_sizes {R i : ℕ} (hi : R ≤ i) (hN : i + d + R < N) {ω : Config 1}
    (hω : ω ∈ Window d n R) :
    n ≤ size (interval N) (openBonds (see (-i) N ω)) ⟨i, by omega⟩ ∧
      n ≤ size (interval N) (openBonds (see (-i) N ω)) ⟨i + d, by omega⟩ := by
  have hk : (-R : ℤ) = -i + ((i - R : ℕ) : ℤ) := by omega
  have h : i - R + (2 * R + d + 1) ≤ N := by omega
  constructor
  · refine (hω.2.1.trans (size_see_le ω hk h _)).trans_eq ?_
    congr 1
    exact Fin.ext (by simp only [shift]; omega)
  · refine (hω.2.2.trans (size_see_le ω hk h _)).trans_eq ?_
    congr 1
    exact Fin.ext (by simp only [shift]; omega)

theorem window_mono (d n : ℕ) : Monotone (Window d n) := fun R R' h ω hω ↦
  ⟨hω.1, window_sizes h (by omega) hω⟩

/-- The pair `{i, i + d}` of an interval. -/
def pairAt (hd : 0 < d) (i : ℕ) (h : i + d < N) : IntervalEdge N :=
  ⟨(⟨i, by omega⟩, ⟨i + d, h⟩), Nat.lt_add_of_pos_right hd⟩

/-- The probability of the window event is at most that of the event at any position of a long
interval. -/
theorem window_le (K : ℕ → ℝ≥0) (hd : 0 < d) {R i : ℕ} (hi : R ≤ i) (hN : i + d + R < N) :
    (lineLaw K).real (Window d n R) ≤ bitMean (fun e ↦ rate K N e)
      fun ξ ↦ if Apart n ξ (pairAt hd i (by omega)) then 1 else 0 := by
  rw [← lineLaw_see K (-i) N fun ξ ↦ Apart n ξ (pairAt hd i (by omega))]
  refine measureReal_mono fun ω hω ↦ ⟨fun hl ↦ hω.1 ?_, window_sizes hi hN hω⟩
  have h := connected_of_linked hl
  simp only [pairAt] at h
  rwa [neg_add_cancel, Nat.cast_add, neg_add_cancel_left] at h

theorem window_bound (K : ℕ → ℝ≥0) (hd : 0 < d) (hn : 0 < n)
    (hp : 1 ≤ (openProb (K d) : ℝ) * n) (R : ℕ) :
    (lineLaw K).real (Window d n R) * √((openProb (K d) : ℝ) * n) ≤ 11 := by
  set q := (lineLaw K).real (Window d n R)
  set r := √((openProb (K d) : ℝ) * n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hM (M : ℕ) : M * (q * r) ≤ 11 * (M + 2 * R + d) := by
    let N := M + 2 * R + d
    let φ : Fin M → IntervalEdge N := fun j ↦ pairAt hd (R + j) (by omega)
    have hφ : φ.Injective := fun j j' h ↦ by
      have h' : R + (j : ℕ) = R + j' := congrArg (fun e : IntervalEdge N ↦ (e.1.1 : ℕ)) h
      exact Fin.ext (by omega)
    let F : IntervalEdge N → ℝ := fun e ↦
      bitMean (fun e ↦ rate K N e) fun ξ ↦ if Apart n ξ e then 1 else 0
    have hF (e : IntervalEdge N) : 0 ≤ F e :=
      bitMean_nonneg (fun e ↦ (rate K N e).2) fun ξ ↦ by split_ifs <;> norm_num
    have h₁ : M * q ≤ ∑ e : IntervalEdge N with separation e = d, F e := by
      calc (M : ℝ) * q = ∑ _j : Fin M, q := by rw [sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ ∑ j, F (φ j) := sum_le_sum fun j _ ↦ window_le K hd (by omega) (by omega)
        _ = ∑ e ∈ univ.image φ, F e := (sum_image fun _ _ _ _ h ↦ hφ h).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
              obtain ⟨j, -, rfl⟩ := mem_image.mp he
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              simp only [separation, φ, pairAt]
              omega) fun e _ _ ↦ hF e
    calc (M : ℝ) * (q * r) = M * q * r := by ring
      _ ≤ (∑ e : IntervalEdge N with separation e = d, F e) * r :=
          mul_le_mul_of_nonneg_right h₁ hr
      _ ≤ 11 * N := sum_apart_le K N hn hp
      _ = _ := by simp only [N]; push_cast; ring
  by_contra! hlt
  obtain ⟨M, hM'⟩ := exists_nat_gt (11 * (2 * R + d) / (q * r - 11))
  rw [div_lt_iff₀ (by linarith)] at hM'
  have := hM M
  nlinarith

/-! ### Exhaustion -/

/-- The configuration seen from `d`. -/
def seenFrom (d : ℕ) (ω : Config 1) : Config 1 := fun e ↦ ω (e.map (· + point d))

theorem connected_seenFrom {ω : Config 1} {y : Vertex 1} (h : Connected ω (point d) y) :
    Connected (seenFrom d ω) 0 (y - point d) := by
  have h' : Connected (seenFrom d ω) (point d - point d) (y - point d) :=
      h.lift (fun x ↦ x - point d) fun x y hxy ↦ by
    refine ⟨fun he ↦ hxy.1 (sub_left_injective he), ?_⟩
    have := hxy.2
    simpa [seenFrom] using this
  rwa [sub_self] at h'

theorem exists_finset {s : Set (Vertex 1)} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ T : Finset (Vertex 1), T.card = n ∧ ∀ y ∈ T, y ∈ s := by
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h
  have hf : t.Finite := Set.finite_of_encard_eq_coe ht
  refine ⟨hf.toFinset, ?_, fun y hy ↦ hts (hf.mem_toFinset.mp hy)⟩
  rw [hf.encard_eq_coe_toFinset_card] at ht
  exact_mod_cast ht

theorem subset_iUnion_window (d n : ℕ) : {ω : Config 1 | ¬Connected ω 0 (point d) ∧
    (n : ℕ∞) ≤ (cluster ω 0).encard ∧ (n : ℕ∞) ≤ (cluster ω (point d)).encard} ⊆
      ⋃ R, Window d n R := by
  rintro ω ⟨hc, h₀, h₁⟩
  have hL₀ : ω ∈ LargeAt n := by
    obtain ⟨T, hT, h⟩ := exists_finset h₀
    exact ⟨T, hT, h⟩
  have hL₁ : seenFrom d ω ∈ LargeAt n := by
    obtain ⟨T, hT, h⟩ := exists_finset h₁
    refine ⟨T.image (· - point d), ?_, fun y hy ↦ ?_⟩
    · rw [card_image_of_injective _ sub_left_injective, hT]
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact connected_seenFrom (h z hz)
  rw [largeAt_eq_iUnion] at hL₀ hL₁
  obtain ⟨R₀, hR₀⟩ := Set.mem_iUnion.mp hL₀
  obtain ⟨R₁, hR₁⟩ := Set.mem_iUnion.mp hL₁
  have hsee : seeBox R₁ (seenFrom d ω) = see (d - R₁) (2 * R₁ + 1) ω := by
    funext e
    simp only [seeBox, see, linePair, seenFrom, Sym2.map_mk]
    refine congrArg ω (congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_) <;>
    · funext i
      simp only [point, Pi.add_apply]
      ring
  simp only [Set.mem_ofPred_eq, hsee] at hR₁
  simp only [Set.mem_ofPred_eq, seeBox] at hR₀
  refine Set.mem_iUnion.mpr ⟨max R₀ R₁, hc, ?_, ?_⟩
  · refine (hR₀.trans (size_see_le ω (b := -(max R₀ R₁ : ℕ)) (k := max R₀ R₁ - R₀)
      (N := 2 * max R₀ R₁ + d + 1) (by omega) (by omega) _)).trans_eq ?_
    congr 1
    exact Fin.ext (by simp only [shift, center]; omega)
  · refine (hR₁.trans (size_see_le ω (b := -(max R₀ R₁ : ℕ)) (k := d + max R₀ R₁ - R₁)
      (N := 2 * max R₀ R₁ + d + 1) (by omega) (by omega) _)).trans_eq ?_
    congr 1
    exact Fin.ext (by simp only [shift, center]; omega)

end TwoClusters

open TwoClusters

/-- **Two large clusters.** The probability that `0` and `d` lie in different clusters with at least
`n` points each is at most `11 / √(p n)`, where `p = 1 - exp (-K d)`. Both clusters may be
infinite. -/
theorem two_clusters_le (K : ℕ → ℝ≥0) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (lineLaw K).real {ω | ¬ Connected ω 0 (point d) ∧ (n : ℕ∞) ≤ (cluster ω 0).encard ∧
      (n : ℕ∞) ≤ (cluster ω (point d)).encard} * √((openProb (K d) : ℝ) * n) ≤ 11 := by
  rcases lt_or_ge ((openProb (K d) : ℝ) * n) 1 with hp | hp
  · refine (mul_le_mul measureReal_le_one (Real.sqrt_le_one.mpr hp.le) (Real.sqrt_nonneg _)
      zero_le_one).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_right (measureReal_mono (subset_iUnion_window d n))
    (Real.sqrt_nonneg _)).trans ?_
  have hlim : Tendsto (fun R ↦ (lineLaw K).real (Window d n R)) atTop
      (𝓝 ((lineLaw K).real (⋃ R, Window d n R))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (window_mono d n))
  exact le_of_tendsto' (hlim.mul_const _) fun R ↦ window_bound K hd hn hp R

/-- So `0` and `d` are almost surely not in two different infinite clusters if `K d > 0`. -/
theorem ae_connected_of_infinite {K : ℕ → ℝ≥0} {d : ℕ} (hd : 0 < d) (hKd : 0 < K d) :
    ∀ᵐ ω ∂lineLaw K,
      ω ∈ InfiniteAt 0 → ω ∈ InfiniteAt (point d) → Connected ω 0 (point d) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  set q := (lineLaw K).real {ω | ¬(ω ∈ InfiniteAt 0 → ω ∈ InfiniteAt (point d) →
    Connected ω 0 (point d))} with hq
  have hp : 0 < (openProb (K d) : ℝ) := by
    have : Real.exp (-(K d : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (NNReal.coe_pos.mpr hKd))
    simpa [openProb, Bond.activation] using this
  have hb (n : ℕ) (hn : 0 < n) : q * √((openProb (K d) : ℝ) * n) ≤ 11 := by
    refine (mul_le_mul_of_nonneg_right (measureReal_mono fun ω hω ↦ ?_)
      (Real.sqrt_nonneg _)).trans (two_clusters_le K hd hn)
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
    exact ⟨hω.2.2, by rw [Set.Infinite.encard_eq hω.1]; exact le_top,
      by rw [Set.Infinite.encard_eq hω.2.1]; exact le_top⟩
  by_contra hne
  have hq₀ : 0 < q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((11 / q) ^ 2 / (openProb (K d) : ℝ))
  have hn₀ : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  rw [div_lt_iff₀ hp, mul_comm] at hn
  have h₁ := Real.lt_sqrt_of_sq_lt hn
  have h₂ := hb n hn₀
  rw [div_lt_iff₀ hq₀] at h₁
  linarith

end StatMech.Excess
