module

public import StatMech.Percolation.Irregular.Margin
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Regular blocks

The points of one residue class modulo `L > 2 R` have disjoint windows of radius `R`, so their
indicators of a large cluster are independent. By Hoeffding's inequality the number of such points
in a class is close to its mean (`real_count_le`), and so is their number in a block whose length is
a multiple of `L` (`prob_cnt_le`). With the union bound all the dyadic subintervals of a block have
the right number of points (`prob_not_regular_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory ProbabilityTheory
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_exists_le)
open TwoClusters (seenFrom)
open Renorm (Local seenFrom_mem_rich real_rich local_rich real_seenFrom measurableSet_rich)

variable {N R n L T : ℕ} {K : ℕ → ℝ≥0}

/-- The probability that `0` has a cluster with at least `n` points in the window of radius `R`. -/
def richness (K : ℕ → ℝ≥0) (R n : ℕ) : ℝ := (lineLaw K).real (Rich R n 0)

/-! ### One residue class -/

/-- The indicator of a rich point, minus its mean. -/
def excessRich (K : ℕ → ℝ≥0) (R n : ℕ) (ω : Config 1) : ℝ :=
  (if ω ∈ Rich R n ((R : ℤ) + 1) then 1 else 0) - richness K R n

theorem local_excessRich (hL : 2 * R < L) : Local L (excessRich K R n) := fun ω ω' h ↦ by
  have := local_rich (R := R) (n := n) (M := L) (x := R) le_rfl (by omega) ω ω' h
  simp only [excessRich, this]

theorem subgaussian_excessRich (t : ℕ) :
    HasSubgaussianMGF (fun ω ↦ excessRich K R n (seenFrom (t * L) ω)) (1 / 4) (lineLaw K) := by
  let A : Set (Config 1) := {ω | seenFrom (t * L) ω ∈ Rich R n ((R : ℤ) + 1)}
  have hA : MeasurableSet A := Renorm.measurable_seenFrom _ (measurableSet_rich _ _ _)
  have h₁ : (lineLaw K)[A.indicator (1 : Config 1 → ℝ)] = richness K R n := by
    rw [integral_indicator_one hA, richness, ← real_rich K R n ((R : ℤ) + 1)]
    exact real_seenFrom K _ (measurableSet_rich _ _ _)
  have h₂ := hasSubgaussianMGF_of_mem_Icc (μ := lineLaw K) (X := A.indicator (1 : Config 1 → ℝ))
    (a := 0) (b := 1) (measurable_one.indicator hA).aemeasurable (.of_forall fun ω ↦ by
      by_cases h : ω ∈ A <;> simp [h])
  rw [h₁] at h₂
  convert h₂ using 1
  · funext ω
    simp only [excessRich, Set.indicator, A, Set.mem_ofPred_eq, Pi.one_apply]
  · simp only [sub_zero, nnNorm_one]
    norm_num

/-- **Hoeffding's inequality** for the rich points in one residue class. -/
theorem real_count_le (hL : 2 * R < L) {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) :
    (lineLaw K).real {ω | ε * T ≤ |∑ t ∈ range T, excessRich K R n (seenFrom (t * L) ω)|} ≤
      2 * Real.exp (-(2 * ε ^ 2 * T)) := by
  have hind := (local_excessRich (K := K) (n := n) hL).iIndepFun K
  have hsub (t : ℕ) := subgaussian_excessRich (K := K) (R := R) (n := n) (L := L) t
  have hexp : Real.exp (-(ε * T) ^ 2 / (2 * ((∑ _t ∈ range T, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) =
      Real.exp (-(2 * ε ^ 2 * T)) := by
    congr 1
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp
      ring
  have h₁ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := range T)
    (fun t _ ↦ hsub t) (by positivity : 0 ≤ ε * T)
  have h₂ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (s := range T)
    (fun t _ ↦ (hsub t).neg) (by positivity : 0 ≤ ε * T)
  rw [hexp] at h₁ h₂
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm))
  rcases le_abs.mp (show ε * T ≤ |∑ t ∈ range T, excessRich K R n (seenFrom (t * L) ω)| from hω)
    with h | h
  · exact .inl h
  · refine .inr ?_
    simpa only [Set.mem_ofPred_eq, Function.comp_apply, sum_neg_distrib] using h

/-! ### Blocks -/

theorem cnt_eq_sum (A : Finset (Fin N)) (o n : ℕ) : cnt A o n =
    ∑ i ∈ range n, if ∃ h : o + i < N, (⟨o + i, h⟩ : Fin N) ∈ A then (1 : ℝ) else 0 := by
  induction n with
  | zero =>
    have : seg N o 0 = ∅ := by
      ext x
      simp only [mem_seg, notMem_empty, iff_false]
      omega
    rw [cnt, this, inter_empty, card_empty, range_zero, sum_empty, Nat.cast_zero]
  | succ n ih =>
    rw [cnt_add, ih, sum_range_succ]
    congr 1
    have hs (x : Fin N) : x ∈ A ∩ seg N (o + n) 1 ↔ x ∈ A ∧ (x : ℕ) = o + n := by
      rw [mem_inter, mem_seg]
      exact and_congr_right fun _ ↦ by omega
    split_ifs with h
    · obtain ⟨hN, hA⟩ := h
      have : A ∩ seg N (o + n) 1 = {⟨o + n, hN⟩} := by
        ext x
        rw [hs, mem_singleton, Fin.ext_iff]
        refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨?_, hx⟩⟩
        rwa [show x = ⟨o + n, hN⟩ from Fin.ext hx]
      rw [cnt, this, card_singleton, Nat.cast_one]
    · have : A ∩ seg N (o + n) 1 = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ h ?_
        obtain ⟨hA, hx⟩ := (hs x).mp hx
        have hN : o + n < N := hx ▸ x.2
        refine ⟨hN, ?_⟩
        rwa [show (⟨o + n, hN⟩ : Fin N) = x from Fin.ext hx.symm]
      rw [cnt, this, card_empty, Nat.cast_zero]

theorem sum_range_mul (f : ℕ → ℝ) (L T : ℕ) :
    ∑ i ∈ range (L * T), f i = ∑ r ∈ range L, ∑ t ∈ range T, f (r + t * L) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [mul_add_one, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_range_succ, add_comm r, mul_comm L]

theorem cnt_rich (ω : IntervalEdge N → Bool) (o n' : ℕ) : cnt (rich R n ω) o n' =
    ∑ i ∈ range n', if RichAt R n ω (o + i) then (1 : ℝ) else 0 := by
  rw [cnt_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine propext ⟨fun ⟨_, h⟩ ↦ mem_rich.mp h, fun h ↦ ?_⟩
  exact ⟨by obtain ⟨h', _⟩ := h; omega, mem_rich.mpr h⟩

/-- **The number of rich points in a block** is close to its mean. -/
theorem prob_cnt_le (hL : 2 * R < L) {o : ℕ} (h₁ : R ≤ o) (h₂ : o + L * T + R ≤ N) {ε : ℝ}
    (hε : 0 ≤ ε) : prob (rate K N) (fun ω ↦ ε * (L * T : ℕ) <
      |cnt (rich R n ω) o (L * T) - richness K R n * (L * T : ℕ)|) ≤
        L * (2 * Real.exp (-(2 * ε ^ 2 * T))) := by
  let D (r : ℕ) (ω : IntervalEdge N → Bool) : ℝ :=
    ∑ t ∈ range T, ((if RichAt R n ω (o + (r + t * L)) then 1 else 0) - richness K R n)
  have hD (ω : IntervalEdge N → Bool) : cnt (rich R n ω) o (L * T) - richness K R n * (L * T : ℕ) =
      ∑ r ∈ range L, D r ω := by
    simp only [D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [cnt_rich, sum_range_mul fun i ↦ if RichAt R n ω (o + i) then (1 : ℝ) else 0]
    push_cast
    ring
  have hr (r : ℕ) (hr : r ∈ range L) : prob (rate K N) (fun ω ↦ ε * T ≤ |D r ω|) ≤
      2 * Real.exp (-(2 * ε ^ 2 * T)) := by
    have hr := mem_range.mp hr
    refine le_trans (le_of_eq ?_) (real_count_le (K := K) (n := n) hL hε T)
    rw [prob, ← lineLaw_see K ((R : ℤ) + 1 - o - r) N fun ω ↦ ε * T ≤ |D r ω|]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, D]
    have he : ∀ t ∈ range T, ((if RichAt R n (see ((R : ℤ) + 1 - o - r) N ω) (o + (r + t * L))
        then 1 else 0) - richness K R n : ℝ) = excessRich K R n (seenFrom (t * L) ω) := by
      intro t ht
      have ht' : t * L + L ≤ L * T := by
        have := Nat.mul_le_mul_left L (mem_range.mp ht)
        rw [Nat.mul_succ, mul_comm] at this
        exact this
      rw [excessRich]
      congr 2
      rw [richAt_see _ (by omega) (by omega), seenFrom_mem_rich]
      push_cast
      congr! 2
      ring
    rw [sum_congr rfl he]
  refine (prob_mono (Q := fun ω ↦ ∃ r ∈ range L, ε * T ≤ |D r ω|) fun ω hω ↦ ?_).trans
    ((prob_exists_le _ _ _).trans ((sum_le_sum hr).trans_eq ?_))
  · by_contra! hno
    rw [hD] at hω
    have h := (abs_sum_le_sum_abs (fun r ↦ D r ω) (range L)).trans
      (sum_le_sum fun r hr ↦ (hno r hr).le)
    rw [sum_const, card_range, nsmul_eq_mul] at h
    push_cast at hω
    linarith
  · rw [sum_const, card_range, nsmul_eq_mul]

/-- **Regular blocks.** All dyadic subintervals have the right number of rich points. -/
theorem prob_not_regular_le (hL : 2 * R < L) {c Γ : ℕ} (h₁ : R ≤ c)
    (h₂ : c + len (L * T) Γ 0 + R ≤ N) : prob (rate K N)
      (fun ω ↦ ¬Regular (rich R n ω) (richness K R n) (L * T) Γ c) ≤
        (Γ + 1) * 2 ^ (Γ + 1) * (L * (2 * Real.exp (-(2 * (richness K R n / 100) ^ 2 * T)))) := by
  set ϑ := richness K R n with hϑ
  have hϑ₀ : 0 ≤ ϑ := measureReal_nonneg
  set b := (L : ℝ) * (2 * Real.exp (-(2 * (ϑ / 100) ^ 2 * T))) with hb
  have hb₀ : 0 ≤ b := by positivity
  let P (p : ℕ × ℕ) (ω : IntervalEdge N → Bool) : Prop :=
    ϑ / 100 * (L * (T * 2 ^ p.1) : ℕ) < |cnt (rich R n ω) (c + p.2 * (L * (T * 2 ^ p.1)))
      (L * (T * 2 ^ p.1)) - ϑ * (L * (T * 2 ^ p.1) : ℕ)|
  let s : Finset (ℕ × ℕ) := (range (Γ + 1)).biUnion fun j ↦
    (range (2 ^ (Γ + 1 - j))).map ⟨fun r ↦ (j, r), Prod.mk_right_injective j⟩
  have hs {j r : ℕ} : (j, r) ∈ s ↔ j ≤ Γ ∧ r < 2 ^ (Γ + 1 - j) := by
    simp only [s, mem_biUnion, mem_range, mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨j', hj, r', hr, rfl, rfl⟩
      exact ⟨by omega, hr⟩
    · exact fun ⟨hj, hr⟩ ↦ ⟨j, by omega, r, hr, rfl, rfl⟩
  have hcard : (#s : ℝ) ≤ (Γ + 1) * 2 ^ (Γ + 1) := by
    have : #s ≤ (Γ + 1) * 2 ^ (Γ + 1) := by
      refine card_biUnion_le.trans
        ((sum_le_sum (g := fun _ ↦ 2 ^ (Γ + 1)) fun j _ ↦ ?_).trans_eq ?_)
      · rw [card_map, card_range]
        exact Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
      · rw [sum_const, card_range, smul_eq_mul]
    exact_mod_cast this
  have hP (p : ℕ × ℕ) (hp : p ∈ s) : prob (rate K N) (P p) ≤ b := by
    obtain ⟨j, r⟩ := p
    obtain ⟨hj, hr⟩ := hs.mp hp
    have hlen : (r + 1) * (L * (T * 2 ^ j)) ≤ len (L * T) Γ 0 := by
      refine (Nat.mul_le_mul_right _ hr).trans_eq ?_
      rw [len, Nat.sub_zero, show Γ + 1 = Γ + 1 - j + j by omega, pow_add,
        show Γ + 1 - j + j - j = Γ + 1 - j by omega]
      ring
    rw [add_mul, one_mul] at hlen
    have h₃ : c + r * (L * (T * 2 ^ j)) + L * (T * 2 ^ j) + R ≤ N := by omega
    refine (prob_cnt_le hL (h₁.trans (Nat.le_add_right _ _)) h₃ (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))) (by norm_num))
      (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right T (by positivity))
  refine (prob_mono (Q := fun ω ↦ ∃ p ∈ s, P p ω) fun ω hω ↦ ?_).trans
    ((prob_exists_le _ _ _).trans ((sum_le_sum hP).trans ?_))
  · unfold Regular at hω
    push Not at hω
    obtain ⟨j, hj, r, hr, h⟩ := hω
    refine ⟨(j, r), hs.mpr ⟨hj, hr⟩, ?_⟩
    simp only [P]
    rw [← mul_assoc L T]
    refine lt_of_eq_of_lt ?_ h
    ring
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hb₀

end Chain
end StatMech.Excess
