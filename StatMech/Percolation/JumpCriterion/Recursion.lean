module

public import StatMech.Percolation.CriticalDensity.LowerExit
public import StatMech.Percolation.CriticalDensity.ScaleChoice

/-!
# The recursion between scales in terms of the domain energy

`crossing K N = Φ(N) = ∑ d ≥ 1, min d N * K d` is the total rate between an interval of `N` points
and one side of it. The costs of passing from scale `n` to scale `C n` are increments of `Φ`: pairs
longer than `n` near a block cost at most a multiple of `Φ(n) - Φ(n / 2)`, and the bridges over a
block cost about `θ² (Φ(C n) - Φ(n))`. No bound on `K d` for single `d` is used.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.Excess.Lower
namespace StatMech.Excess

variable {K : ℕ → ℝ≥0} {n L R : ℕ}

/-- `p(n)`: the probability that the block `[-3 n, 3 n)` is not crossed by a path of open pairs of
length at most `n` that all touch the block. -/
def missProb (K : ℕ → ℝ≥0) (n : ℕ) : ℝ := (lawZ K).real (Crossed n 0)ᶜ

theorem missProb_eq (K : ℕ → ℝ≥0) (n : ℕ) : missProb K n = 1 - (lawZ K).real (Crossed n 0) :=
  probReal_compl_eq_one_sub (measurableSet_of_finite (finite_crossed n 0))

theorem missProb_pos (K : ℕ → ℝ≥0) (n : ℕ) : 0 < missProb K n := by
  rw [missProb_eq]
  exact not_crossed_pos K n 0

namespace Jump

/-! ### Increments of `Φ` -/

/-- Finitely many terms of the series for `Φ(N) - Φ(M)`. -/
theorem sum_le_crossing_sub (hK : Summable K) {M N : ℕ} (h : M ≤ N) (s : Finset ℕ) :
    ∑ d ∈ s, (((min (d + 1) N : ℕ) : ℝ) - (min (d + 1) M : ℕ)) * K (d + 1) ≤
      crossing K N - crossing K M := by
  have h₁ := summable_min hK N
  have h₂ := summable_min hK M
  rw [crossing, crossing, ← h₁.tsum_sub h₂]
  simp only [sub_mul]
  refine (h₁.sub h₂).sum_le_tsum s fun d _ ↦ ?_
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (NNReal.coe_nonneg _)

theorem crossing_mono (hK : Summable K) : Monotone (crossing K) := fun M N h ↦ by
  simpa using sum_le_crossing_sub hK h ∅

theorem crossing_nonneg (K : ℕ → ℝ≥0) (N : ℕ) : 0 ≤ crossing K N :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)

/-- The rates of the pairs longer than an even `n` satisfy
`n ∑ d > n, K d ≤ 2 (Φ(n) - Φ(n / 2))`. -/
theorem mul_sum_long_le (hK : Summable K) (hn : Even n) (L : ℕ) :
    n * ∑ l ∈ range L, (K (n + 1 + l) : ℝ) ≤ 2 * (crossing K n - crossing K (n / 2)) := by
  obtain ⟨m, rfl⟩ := hn
  have h := sum_le_crossing_sub hK (by omega : (m + m) / 2 ≤ m + m)
    ((range L).map (addLeftEmbedding (m + m)))
  rw [sum_map] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h zero_le_two)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [addLeftEmbedding_apply, min_eq_right (by omega), min_eq_right (by omega),
    (by omega : (m + m) / 2 = m), (by omega : m + m + l + 1 = m + m + 1 + l)]
  push_cast
  ring

/-- The pairs `(i, j)` with the same sum `e` are at most `e + 1` many. -/
theorem sum_sum_le {f : ℕ → ℝ} (hf : ∀ e, 0 ≤ f e) (L M : ℕ) :
    ∑ i ∈ range L, ∑ j ∈ range L, (if i + j < M then f (i + j) else 0) ≤
      ∑ e ∈ range M, (e + 1) * f e := by
  rw [← sum_product', ← sum_filter, ← sum_fiberwise_of_maps_to (t := range M)
    (g := fun x : ℕ × ℕ ↦ x.1 + x.2) fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2]
  refine sum_le_sum fun e _ ↦ ?_
  rw [sum_congr rfl fun x hx ↦ congrArg f (mem_filter.mp hx).2, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf e)
  have h : #{x ∈ {x ∈ range L ×ˢ range L | x.1 + x.2 < M} | x.1 + x.2 = e} ≤ e + 1 := by
    rw [← Nat.card_antidiagonal e]
    exact card_le_card fun x hx ↦ mem_antidiagonal.mpr (mem_filter.mp hx).2
  exact_mod_cast h

/-- The rates of the pairs of length at most `L` that jump over a block of `6 n` points add up to at
most `Φ(L) - Φ(n)`. -/
theorem sum_jump_le_crossing (hK : Summable K) (hnL : n ≤ L) :
    ∑ i ∈ range L, ∑ j ∈ range L,
      (if i + j < L - 6 * n then (K (6 * n + 1 + (i + j)) : ℝ) else 0) ≤
        crossing K L - crossing K n := by
  refine (sum_sum_le (f := fun e ↦ (K (6 * n + 1 + e) : ℝ)) (fun e ↦ NNReal.coe_nonneg _)
    L (L - 6 * n)).trans ?_
  refine le_trans ?_ (sum_le_crossing_sub hK hnL
    ((range (L - 6 * n)).map (addLeftEmbedding (6 * n))))
  rw [sum_map]
  refine sum_le_sum fun e he ↦ ?_
  have he := mem_range.mp he
  rw [addLeftEmbedding_apply, (by omega : 6 * n + e + 1 = 6 * n + 1 + e)]
  refine mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg _)
  rw [min_eq_left (by omega), min_eq_right (by omega)]
  push_cast
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### The two estimates -/

/-- No open pair longer than `n` has an endpoint within distance `k n` of `c`, with probability at
least `exp (-8 k (Φ(n) - Φ(n / 2)))`. -/
theorem quiet_ge_crossing (hK : Summable K) (hn : Even n) (L k : ℕ) (c : ℤ) :
    Real.exp (-(8 * k * (crossing K n - crossing K (n / 2)))) ≤
      (lawZ K).real (Quiet n L (k * n) c) := by
  refine le_trans ?_ (harris_forall (fun i ↦ ⟨{_}, by
    rw [Finset.coe_singleton]; exact det_bit _ false⟩) fun i ↦ closed_anti _)
  change _ ≤ ∏ i : (Fin (2 * (k * n)) × Fin L) × Bool, (lawZ K).real {ω | ω _ = false}
  simp only [lawZ_closed]
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
  have hgap (i : (Fin (2 * (k * n)) × Fin L) × Bool) :
      gap s(c - (k * n : ℕ) + (i.1.1 : ℕ), c - (k * n : ℕ) + (i.1.1 : ℕ) +
        (if i.2 then (n + 1 + (i.1.2 : ℕ) : ℤ) else -(n + 1 + (i.1.2 : ℕ)))) =
        n + 1 + (i.1.2 : ℕ) := by
    rw [gap_mk]
    split_ifs <;> omega
  simp only [hgap]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range fun l ↦ (K (n + 1 + l) : ℝ)]
  have h := mul_le_mul_of_nonneg_left (mul_sum_long_le hK hn L) (by positivity : (0 : ℝ) ≤ 4 * k)
  push_cast
  linarith

/-- A block is unbridged with probability at least
`exp (-(κ (Φ(C n) - Φ(n)) + 40 (Φ(n) - Φ(n / 2))))`, when pairs up to length `C n` are taken into
account. -/
theorem unbridged_ge_crossing (hK : Summable K) (hn : Even n) {C : ℕ} (hC : 1 ≤ C) {κ q : ℝ}
    (hκ : 0 ≤ κ)
    (hB : ∀ u v : ℤ, 6 * n < (u - v).natAbs →
      (lawZ K).real (Bridge (C * n) R u v) ≤ K (u - v).natAbs * q)
    (hq : ∀ d > n, Real.exp (-(κ * K d)) ≤ 1 - K d * q) (c : ℤ) :
    Real.exp (-(κ * (crossing K (C * n) - crossing K n) +
      40 * (crossing K n - crossing K (n / 2)))) ≤ (lawZ K).real (Unbridged n (C * n) R c) := by
  refine le_trans ?_ (harris_inter (finite_noBridge _ _ _ _) (finite_quiet _ _ _ _)
    (noBridge_anti _ _ _ _) (quiet_anti _ _ _ _))
  rw [neg_add, Real.exp_add]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le measureReal_nonneg
  · refine le_trans ?_ (harris_forall (fun i ↦ (finite_bridge _ _ _ _).imp fun _ h ↦ h.compl)
      fun i ω ω' h ↦ mt (bridge_mono _ _ _ _ h))
    have h (i : Fin (C * n) × Fin (C * n)) :
        Real.exp (-(κ * (if (i.1 : ℕ) + i.2 < C * n - 6 * n then
          (K (6 * n + 1 + ((i.1 : ℕ) + i.2)) : ℝ) else 0))) ≤ (lawZ K).real
          (Bridge (C * n) R (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)))ᶜ := by
      have hg : ((c - 3 * n - 1 - (i.1 : ℕ)) - (c + 3 * n + (i.2 : ℕ))).natAbs =
          6 * n + 1 + (i.1 + i.2) := by omega
      rw [probReal_compl_eq_one_sub (measurableSet_of_finite (finite_bridge _ _ _ _))]
      split_ifs with hi
      · have h₁ := hB (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)) (by omega)
        have h₂ := hq (6 * n + 1 + (i.1 + i.2)) (by omega)
        rw [hg] at h₁
        linarith
      · have : Bridge (C * n) R (c - 3 * n - 1 - (i.1 : ℕ)) (c + 3 * n + (i.2 : ℕ)) = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hω ↦ by
            have := hω.1.1
            omega
        rw [this]
        simp
    refine le_trans ?_ (prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ h i)
    rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    refine le_trans (le_of_eq ?_) (sum_jump_le_crossing hK (Nat.le_mul_of_pos_left n hC))
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun i ↦ ∑ j ∈ range (C * n),
      (if i + j < C * n - 6 * n then (K (6 * n + 1 + (i + j)) : ℝ) else 0)]
    exact sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦
      (if (i : ℕ) + j < C * n - 6 * n then (K (6 * n + 1 + ((i : ℕ) + j)) : ℝ) else 0)) _
  · refine le_trans (le_of_eq ?_) (quiet_ge_crossing hK hn (C * n) 5 c)
    norm_num

end Jump

open Jump

/-- **The recursion between scales.** For every `ρ > θ` and `ε > 0` there is an `n₀` such that for
all `C ≥ 9` and all even `n ≥ n₀`
`p(C n) ≥ (C / 36) min(p(n), 1 / C) exp (-(1 + ε) ρ² (Φ(C n) - Φ(n)) - 40 (Φ(n) - Φ(n / 2)))`. -/
theorem exists_recursion (hK : Summable K) {ρ ε : ℝ} (hρ : theta K < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ C : ℕ, 9 ≤ C → ∀ n ≥ n₀, Even n →
      (C : ℝ) / 36 * min (missProb K n) (1 / C) *
        Real.exp (-((1 + ε) * ρ ^ 2 * (crossing K (C * n) - crossing K n) +
          40 * (crossing K n - crossing K (n / 2)))) ≤ missProb K (C * n) := by
  obtain ⟨ρ₁, hθ, hρ₁⟩ := exists_between hρ
  have hρ₀ : 0 < ρ₁ := (theta_nonneg K).trans_lt hθ
  have hK₀ : Tendsto (fun d ↦ (K d : ℝ)) atTop (𝓝 0) :=
    (NNReal.summable_coe.mpr hK).tendsto_atTop_zero
  obtain ⟨R, hR⟩ := exists_esc_lt hθ
  set η := (ρ ^ 2 - ρ₁ ^ 2) / (2 * R + 1) ^ 2
  have hη : 0 < η := div_pos (by nlinarith) (by positivity)
  have hη' : ρ₁ ^ 2 + (2 * R + 1) ^ 2 * η = ρ ^ 2 := by
    simp only [η]
    field_simp
    ring
  have hq : 0 < ε / ((1 + ε) * (ρ ^ 2 + 1)) := by positivity
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    ((hK₀.eventually_le_const hη).and (hK₀.eventually_le_const hq))
  refine ⟨D + R + 1, fun C hC n hn he ↦ ?_⟩
  have hC₀ : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hU (c : ℤ) := unbridged_ge_crossing (R := R) (q := ρ ^ 2) (κ := (1 + ε) * ρ ^ 2) hK he
    (by omega : 1 ≤ C) (by positivity) (fun u v huv ↦ by
      rw [← hη']
      exact bridge_le (D := D + 1) hR (fun d hd ↦ (hD d (by omega)).1) (by omega) (by omega))
    (fun d hd ↦ by
      have h₁ := (hD d (by omega)).2
      have h₂ : (1 + ε) * (K d * ρ ^ 2) ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at h₁
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + ε) (NNReal.coe_nonneg (K d))]
      refine le_trans (le_of_eq ?_) (exp_le_one_sub hε (by positivity) h₂)
      congr 1
      ring) c
  have ht : 0 ≤ min (missProb K n) (1 / C) := le_min (missProb_pos K n).le (by positivity)
  have h := not_crossed_ge (by omega) (by omega) hU ht
    ((min_le_left _ _).trans_eq (missProb_eq K n)) (by
      rw [← le_div_iff₀ hC₀]
      exact min_le_right _ _)
  rw [missProb_eq K (C * n)]
  refine le_trans ?_ h
  have h₃ : (C : ℝ) / 18 ≤ (C / 9 : ℕ) := by
    have : (C : ℝ) ≤ 18 * (C / 9 : ℕ) := by exact_mod_cast (by omega : C ≤ 18 * (C / 9))
    linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg ht (Real.exp_pos
    (-((1 + ε) * ρ ^ 2 * (crossing K (C * n) - crossing K n) +
      40 * (crossing K n - crossing K (n / 2))))).le)
  linarith

end StatMech.Excess
