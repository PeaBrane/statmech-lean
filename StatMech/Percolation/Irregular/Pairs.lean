module

public import StatMech.Percolation.Irregular.Regularity

/-!
# Few pairs in different clusters

In an interval of `N` points consider the pairs at distances between `n` and `4 n`. The mean number
of these pairs whose ends lie in different clusters with at least `M` points each is at most
`400 N n (n / (β M)) ^ (1 / 2)`, if `K d ≥ (4 / 3) β / d ^ 2` for `d ≥ n` (`sum_apart_le`). This is
the two-ghost inequality for the edges of one layer. The number of points that have a large cluster
in their window but a small cluster in the interval is small by `sum_meager_le`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset MeasureTheory
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_nonneg prob_le_one rates_nonneg)

variable {N M R n L : ℕ} {K : ℕ → ℝ≥0} {β : ℝ≥0}

/-! ### Two large clusters -/

/-- The ends of `e` lie in different clusters with at least `M` points each. -/
def Apart {V E : Type*} [Fintype V] (G : Network V E) (M : ℕ) (A : Finset E) (e : E) : Prop :=
  ¬G.Linked A (G.src e) (G.dst e) ∧ M ≤ size G A (G.src e) ∧ M ≤ size G A (G.dst e)

/-- The pairs at distance at least `n` and less than `4 n`. -/
def middle (N n : ℕ) : Finset (IntervalEdge N) := {e | n ≤ separation e ∧ separation e < 4 * n}

theorem mem_middle {e : IntervalEdge N} :
    e ∈ middle N n ↔ n ≤ separation e ∧ separation e < 4 * n := by simp [middle]

theorem card_middle_le (v : Fin N) :
    #{e ∈ middle N n | e.1.1 = v ∨ e.1.2 = v} ≤ 8 * n := by
  refine (card_le_card_of_injOn (t := Ico (2 * (v : ℕ) + 1 - 4 * n) (2 * v + 4 * n))
    (fun e ↦ (e.1.1 : ℕ) + e.1.2) (fun e he ↦ ?_) fun e he e' he' h ↦ ?_).trans ?_
  · obtain ⟨hm, hv⟩ := mem_filter.mp he
    have h₁ := (mem_middle.mp hm).2
    have h₂ : (e.1.1 : ℕ) < e.1.2 := e.2
    unfold separation at h₁
    rw [mem_coe, mem_Ico]
    dsimp only
    rcases hv with hv | hv <;>
    · have := congrArg Fin.val hv
      omega
  · have h₁ := (mem_filter.mp he).2
    have h₂ := (mem_filter.mp he').2
    have h₃ : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₄ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
    simp only [Fin.ext_iff] at h₁ h₂
    dsimp only at h
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rw [Nat.card_Ico]
    omega

/-- The rate of a pair in the only layer. -/
theorem chainRate_middle (hLn : L ≤ n) {e : IntervalEdge N} (he : e ∈ middle N n) :
    (chainRate K β L n 1 (some 0, e) : ℝ) = β / (4 * n : ℝ) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := mem_middle.mp he
  have h₃ : hlen n 1 (0 : Fin 1) + hlen n 1 (0 : Fin 1) = 4 * n := by
    simp only [hlen, Fin.val_zero, Nat.sub_zero, pow_one]
    ring
  simp only [chainRate, layerRate, part, h₃]
  rw [ite_eq_left ⟨hLn.trans h₁, h₂⟩]
  push_cast
  rfl

theorem apart_merge (ω : Option (Fin 1) × IntervalEdge N → Bool) (i : Option (Fin 1))
    (e : IntervalEdge N) : Apart (layered N 1) M (openBonds ω) (i, e) ↔
      Apart (interval N) M (openBonds (merge ω)) e := by
  have hs (x : Fin N) : size (layered N 1) (openBonds ω) x =
      size (interval N) (openBonds (merge ω)) x := by
    simp only [size, linked_merge]
  simp only [Apart, hs, linked_merge]
  rfl

/-- **Two large clusters.** The mean number of the pairs in different large clusters. -/
theorem sum_apart_le (hL : 0 < L) (hLn : L ≤ n) (hβ : 0 < β) (hβn : (β : ℝ) ≤ n) (hM : 0 < M)
    (hK : ∀ d, L ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d) (hnM : (2 * n : ℝ) ≤ β * M) :
    ∑ e ∈ middle N n, prob (rate K N) (fun ω ↦ Apart (interval N) M (openBonds ω) e) ≤
      400 * (N * n) * √(n / (β * M)) := by
  have hn : 0 < n := hL.trans_le hLn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  let u : Option (Fin 1) × IntervalEdge N → ℝ≥0 := chainRate K β L n 1
  let ι : IntervalEdge N ↪ Option (Fin 1) × IntervalEdge N := ⟨fun e ↦ (some 0, e),
    Prod.mk_right_injective _⟩
  set r : ℝ := β / (4 * n : ℝ) ^ 2 with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith
  have hu {e : IntervalEdge N} (he : e ∈ middle N n) : (u (some 0, e) : ℝ) = r :=
    chainRate_middle hLn he
  have hdeg (v : Fin N) : ∑ p ∈ (middle N n).map ι with (layered N 1).src p = v ∨
      (layered N 1).dst p = v, (openProb (u p) : ℝ) ≤ β / (2 * n) := by
    rw [filter_map, sum_map]
    refine (sum_le_card_nsmul _ _ r fun e he ↦ ?_).trans ?_
    · exact (openProb_le _).trans_eq (hu (mem_filter.mp he).1)
    · rw [nsmul_eq_mul]
      have h₁ : ((#{e ∈ middle N n | e.1.1 = v ∨ e.1.2 = v} : ℕ) : ℝ) ≤ (8 * n : ℕ) :=
        Nat.cast_le.mpr (card_middle_le v)
      refine (mul_le_mul_of_nonneg_right h₁ hr₀.le).trans_eq ?_
      rw [hr]
      push_cast
      field_simp
      ring
  have key := sum_separate_le_of_degree (layered N 1) u ((middle N n).map ι) (h := 1 / M)
    (κ := β / (2 * n)) (by positivity) (by
      rw [div_le_div_iff₀ hM' (by positivity), one_mul]
      exact hnM) fun v ↦ by convert hdeg v
  rw [sum_map, Fintype.card_fin] at key
  have hprob (e : IntervalEdge N) : prob (rate K N)
      (fun ω ↦ Apart (interval N) M (openBonds ω) e) =
        prob u fun ω ↦ Apart (layered N 1) M (openBonds ω) (some 0, e) := by
    simp only [apart_merge]
    exact (bitMean_chainRate (N := N) (Γ := 1) hL hn hK
      fun ω ↦ if Apart (interval N) M (openBonds ω) e then 1 else 0).symm
  have hterm (e : IntervalEdge N) (he : e ∈ middle N n) : r / 2 * ((63 / 100) ^ 2 *
      prob (rate K N) (fun ω ↦ Apart (interval N) M (openBonds ω) e)) ≤
        (openProb (u (ι e)) : ℝ) * bitMean (fun p ↦ (u p : ℝ))
          (fun ω ↦ Separate.gap (layered N 1) (1 / M) (openBonds ω) (ι e)) := by
    have hh : (0 : ℝ) ≤ 1 / M := by positivity
    refine mul_le_mul ?_ ?_ (mul_nonneg (by norm_num) (prob_nonneg _ _)) (openProb _).2.1
    · have := half_le_openProb (r := u (some 0, e)) (by rwa [hu he])
      rwa [hu he] at this
    · rw [hprob, prob, ← bitMean_const_mul]
      refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
      change _ ≤ Separate.gap (layered N 1) (1 / M) (openBonds ω) (some 0, e)
      unfold Separate.gap
      split_ifs with h₁ h₂ h₂
      · exact absurd h₂ h₁.1
      · rw [mul_one, sq]
        exact mul_le_mul (TwoClusters.le_hit hM h₁.2.1) (TwoClusters.le_hit hM h₁.2.2)
          (by norm_num) (hit_mem_Icc hh _).1
      · rw [mul_zero]
      · rw [mul_zero]
        exact mul_nonneg (hit_mem_Icc hh _).1 (hit_mem_Icc hh _).1
  have h₁ := (sum_le_sum hterm).trans key
  rw [← mul_sum, ← mul_sum] at h₁
  set S := ∑ e ∈ middle N n, prob (rate K N) (fun ω ↦ Apart (interval N) M (openBonds ω) e)
  have h₂ : √(β / (2 * n) * (1 / M)) ≤ β / n * √(n / (β * M)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ β / n by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [show (β / n : ℝ) ^ 2 * (n / (β * M)) = β / (n * M) by field_simp, div_mul_div_comm, mul_one]
    refine div_le_div_of_nonneg_left hβ'.le (by positivity) ?_
    nlinarith [mul_pos hn' hM']
  set t := √(n / (β * M) : ℝ)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by norm_num :
    (0 : ℝ) ≤ 4)) (Nat.cast_nonneg N))
  have h₄ : r * S * 3969 ≤ r * (400 * (N * n) * t) * 3969 := by
    have h₅ : (N : ℝ) * (4 * (β / n * t)) = r * (64 * (N * n) * t) := by
      rw [hr]
      field_simp
      ring
    rw [h₅] at h₃
    have h₆ : 0 ≤ r * ((N * n) * t) := by positivity
    nlinarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h₄ (by norm_num)) hr₀

/-! ### Small clusters -/

/-- The probability that `0` has at least `n` points in the window of radius `R` but less than `M`
points in the window of radius `R'`. -/
def meager (K : ℕ → ℝ≥0) (R n R' M : ℕ) : ℝ := (lineLaw K).real (Rich R n 0 \ Rich R' M 0)

theorem meager_nonneg (K : ℕ → ℝ≥0) (R n R' M : ℕ) : 0 ≤ meager K R n R' M := measureReal_nonneg

/-- **Small clusters.** The mean number of the points with a large cluster in their window and a
small cluster in the interval. -/
theorem sum_meager_le {R' : ℕ} (hR : R ≤ R') : ∑ x : Fin N, prob (rate K N)
    (fun ω ↦ x ∈ rich R n ω ∧ size (interval N) (openBonds ω) x < M) ≤
      2 * R' + N * meager K R n R' M := by
  let s : Finset (Fin N) := {x | R' ≤ (x : ℕ) ∧ (x : ℕ) + R' < N}
  have h₁ (x : Fin N) (hx : x ∈ s) : prob (rate K N)
      (fun ω ↦ x ∈ rich R n ω ∧ size (interval N) (openBonds ω) x < M) ≤ meager K R n R' M := by
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hx).2
    rw [prob, ← lineLaw_see K (-(x : ℤ)) N
      fun ω ↦ x ∈ rich R n ω ∧ size (interval N) (openBonds ω) x < M]
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
    obtain ⟨h₃, h₄⟩ := hω
    rw [mem_rich, richAt_see _ (by omega) (by omega), neg_add_cancel] at h₃
    refine ⟨h₃, fun h₅ ↦ h₄.not_ge ?_⟩
    have h₆ : ω ∈ Rich R' M (-(x : ℤ) + (x : ℕ)) := by rwa [neg_add_cancel]
    obtain ⟨_, h₇⟩ := (richAt_see (-(x : ℤ)) h₁ h₂ ω).mpr h₆
    refine h₇.trans ((size_pull _ _ _ _).trans_eq ?_)
    congr 1
    exact Fin.ext (by simp only [shift, center]; omega)
  have h₂ : #sᶜ ≤ 2 * R' := by
    refine (card_le_card_of_injOn (t := range R' ∪ Ico (N - R') N) (fun x : Fin N ↦ (x : ℕ))
      (fun x hx ↦ ?_) fun x _ y _ h ↦ Fin.ext h).trans ((card_union_le _ _).trans ?_)
    · have hx := mem_compl.mp (mem_coe.mp hx)
      simp only [s, mem_filter, mem_univ, true_and, not_and_or] at hx
      have := x.2
      simp only [coe_union, coe_range, coe_Ico, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
      omega
    · rw [card_range, Nat.card_Ico]
      omega
  rw [← sum_add_sum_compl s, add_comm]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ 1 fun x _ ↦ prob_le_one _ _).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast h₂
  · refine (sum_le_card_nsmul _ _ _ h₁).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (meager_nonneg _ _ _ _ _)
    exact (card_le_univ s).trans_eq (Fintype.card_fin N)

end Chain
end StatMech.Excess
