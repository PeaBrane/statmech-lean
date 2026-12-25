module

public import StatMech.Percolation.Irregular.Pairs

/-!
# The lowest level

For a block of length `n` consider the block of the same length at distance `2 n` to its right. Each
point of `F` in the second block has a cluster, and the points of `F` in the first block outside
this cluster are at least as many as those outside the largest cluster. So the loss of the block is
at most a multiple of the number of pairs of `F` in different clusters, with one point in each of
the two blocks (`loss_mul_le`). The mean over all positions of the blocks in an interval counts each
pair at most `n` times, and there are few such pairs (`away_base_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_nonneg prob_le_one rates_nonneg)

variable {N M R n L : ℕ} {K : ℕ → ℝ≥0} {β : ℝ≥0}

/-! ### Two blocks -/

/-- The pairs of points of `F` in different clusters, one in the block with the first point `o` and
one in the block with the first point `o + 2 n`. -/
def across (A : Finset (IntervalEdge N)) (F : Finset (Fin N)) (o n : ℕ) :
    Finset (IntervalEdge N) :=
  {e | (e.1.1 ∈ F ∩ seg N o n ∧ e.1.2 ∈ F ∩ seg N (o + 2 * n) n) ∧
    ¬(interval N).Linked A e.1.1 e.1.2}

variable {A : Finset (IntervalEdge N)} {F : Finset (Fin N)}

/-- The loss of a block in terms of pairs in different clusters. -/
theorem loss_mul_le (hn : 0 < n) (o : ℕ) :
    loss (interval N) A F o n * n * cnt F (o + 2 * n) n ≤ #(across A F o n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hloss : loss (interval N) A F o n * n = cnt F o n - ⨆ x, held (interval N) A F x o n :=
    div_mul_cancel₀ _ hn'.ne'
  have h₁ (y : Fin N) (hy : y ∈ F ∩ seg N (o + 2 * n) n) :
      loss (interval N) A F o n * n ≤ (#{e ∈ across A F o n | e.1.2 = y} : ℝ) := by
    have h₂ := held_le_iSup (G := interval N) (A := A) (F := F) y o n
    have h₃ := cnt_inter_add_sdiff F ({x | (interval N).Linked A y x} : Finset (Fin N)) o n
    have h₄ : cnt (F \ ({x | (interval N).Linked A y x} : Finset (Fin N))) o n ≤
        (#{e ∈ across A F o n | e.1.2 = y} : ℝ) := by
      refine Nat.cast_le.mpr (card_le_card_of_surjOn (fun e ↦ e.1.1) fun x hx ↦ ?_)
      obtain ⟨hx, hs⟩ := mem_inter.mp (mem_coe.mp hx)
      obtain ⟨hF, hl⟩ := mem_sdiff.mp hx
      have h₅ := mem_seg.mp hs
      have h₆ := mem_seg.mp (mem_inter.mp hy).2
      have hlt : x < y := Fin.lt_def.mpr (by omega)
      refine ⟨⟨(x, y), hlt⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        ⟨mem_inter.mpr ⟨hF, hs⟩, hy⟩, fun h ↦ hl (mem_filter.mpr ⟨mem_univ _, h.symm⟩)⟩, rfl⟩), rfl⟩
    rw [hloss]
    unfold held at h₂ ⊢
    linarith
  have h₂ : (#(across A F o n) : ℝ) = ∑ y ∈ F ∩ seg N (o + 2 * n) n,
      (#{e ∈ across A F o n | e.1.2 = y} : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg _ (card_eq_sum_card_fiberwise fun e he ↦ (mem_filter.mp he).2.1.2)
  rw [h₂, cnt, mul_comm, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ h₁

/-- If the second block has enough points of `F`, then the loss is small. -/
theorem loss_le_across (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (o : ℕ) :
    loss (interval N) A F o n ≤ #(across A F o n) / (ν * n ^ 2) +
      if cnt F (o + 2 * n) n < ν * n then 1 else 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h₀ := loss_nonneg (G := interval N) (A := A) (F := F) o n
  split_ifs with h
  · have := loss_le_one (G := interval N) (A := A) (F := F) o n
    have : 0 ≤ (#(across A F o n) : ℝ) / (ν * n ^ 2) := by positivity
    linarith
  · rw [add_zero, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (loss_mul_le hn o)
    rw [show loss (interval N) A F o n * (ν * n ^ 2) =
      loss (interval N) A F o n * n * (ν * n) by ring]
    exact mul_le_mul_of_nonneg_left (not_lt.mp h) (by positivity)

/-! ### All positions -/

/-- The pairs of points of `F` in different clusters at distance between `n` and `4 n`. -/
def split (A : Finset (IntervalEdge N)) (F : Finset (Fin N)) (n : ℕ) : Finset (IntervalEdge N) :=
  {e ∈ middle N n | (e.1.1 ∈ F ∧ e.1.2 ∈ F) ∧ ¬(interval N).Linked A e.1.1 e.1.2}

/-- Each pair is counted at most `n` times. -/
theorem sum_across_le (s : Finset ℕ) : ∑ o ∈ s, #(across A F o n) ≤ n * #(split A F n) := by
  have h₁ (o : ℕ) (e : IntervalEdge N) (he : e ∈ across A F o n) :
      e ∈ split A F n ∧ o ∈ Ico ((e.1.1 : ℕ) + 1 - n) (e.1.1 + 1) := by
    obtain ⟨-, ⟨hx, hy⟩, hl⟩ := mem_filter.mp he
    obtain ⟨hx, hx'⟩ := mem_inter.mp hx
    obtain ⟨hy, hy'⟩ := mem_inter.mp hy
    have h₂ := mem_seg.mp hx'
    have h₃ := mem_seg.mp hy'
    refine ⟨mem_filter.mpr ⟨mem_middle.mpr ?_, ⟨hx, hy⟩, hl⟩, mem_Ico.mpr ?_⟩
    · unfold separation
      omega
    · omega
  calc ∑ o ∈ s, #(across A F o n) = ∑ o ∈ s, ∑ e, if e ∈ across A F o n then 1 else 0 :=
        sum_congr rfl fun o _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul, mul_one,
          filter_mem_eq_inter, univ_inter]
    _ = ∑ e, ∑ o ∈ s, if e ∈ across A F o n then 1 else 0 := sum_comm
    _ ≤ ∑ e, if e ∈ split A F n then n else 0 := sum_le_sum fun e _ ↦ ?_
    _ = n * #(split A F n) := by
        rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, univ_inter, mul_comm]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  split_ifs with he
  · refine (card_le_card fun o ho ↦ (h₁ o e (mem_filter.mp ho).2).2).trans ?_
    rw [Nat.card_Ico]
    omega
  · exact (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun o _ h ↦ he (h₁ o e h).1)).le

/-- Both clusters are large, or one of the two points has a small cluster. -/
theorem card_split_le (A : Finset (IntervalEdge N)) (F : Finset (Fin N)) (n M : ℕ) :
    (#(split A F n) : ℝ) ≤ ∑ e ∈ middle N n, (if Apart (interval N) M A e then 1 else 0) +
      8 * n * ∑ x, if x ∈ F ∧ size (interval N) A x < M then 1 else 0 := by
  let s : Finset (Fin N) := {x | x ∈ F ∧ size (interval N) A x < M}
  have h₁ : split A F n ⊆ (middle N n).filter (fun e ↦ Apart (interval N) M A e) ∪
      s.biUnion fun x ↦ {e ∈ middle N n | e.1.1 = x ∨ e.1.2 = x} := by
    intro e he
    obtain ⟨hm, ⟨hx, hy⟩, hl⟩ := mem_filter.mp he
    by_cases h₂ : size (interval N) A e.1.1 < M
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.1.1, mem_filter.mpr ⟨mem_univ _, hx, h₂⟩,
        mem_filter.mpr ⟨hm, .inl rfl⟩⟩)
    by_cases h₃ : size (interval N) A e.1.2 < M
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.1.2, mem_filter.mpr ⟨mem_univ _, hy, h₃⟩,
        mem_filter.mpr ⟨hm, .inr rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hl, not_lt.mp h₂, not_lt.mp h₃⟩)
  have h₂ : #(split A F n) ≤ #((middle N n).filter fun e ↦ Apart (interval N) M A e) +
      #s * (8 * n) := by
    refine (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le_card_mul _ _ _ fun x _ ↦ card_middle_le x
  refine (Nat.cast_le.mpr h₂).trans_eq ?_
  rw [sum_boole, sum_boole]
  push_cast
  rw [mul_comm (#s : ℝ)]

/-- **The lowest level.** The mean loss of a block of length `n`, if most of the points of `F` lie
in clusters with at least `M` points, and `n / (β M)` is small. -/
theorem away_base_le {M' R' W : ℕ} {ν Q : ℝ} (hRR : R ≤ R') (hL : 0 < L) (hLn : L ≤ n)
    (hβ : 0 < β) (hβn : (β : ℝ) ≤ n) (hM : 0 < M)
    (hK : ∀ d, L ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d) (hnM : (2 * n : ℝ) ≤ β * M) (hν : 0 < ν)
    (hNW : N ≤ W) (hN : 2 * (3 * n + 2 * R) ≤ N)
    (hQ : ∀ o, R ≤ o → o + n + R ≤ N →
      prob (rate K N) (fun ω ↦ cnt (rich R M' ω) o n < ν * n) ≤ Q) :
    away K R M' W n ≤ 2 / ν * (400 * √(n / (β * M)) + 16 * (R' / N) + 8 * meager K R M' R' M) +
      Q := by
  have hn : 0 < n := hL.trans_le hLn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN₀ : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  set s : Finset ℕ := Ico R (N - (3 * n + R) + 1) with hs
  have hcard : (N : ℝ) / 2 ≤ #s := by
    rw [hs, Nat.card_Ico, div_le_iff₀ two_pos]
    exact_mod_cast (by omega : N ≤ (N - (3 * n + R) + 1 - R) * 2)
  have hs' {o : ℕ} (ho : o ∈ s) : R ≤ o ∧ o + 3 * n + R ≤ N := by
    have := mem_Ico.mp ho
    omega
  set P := bitMean (fun e ↦ (rate K N e : ℝ))
    fun ω ↦ (#(split (openBonds ω) (rich R M' ω) n) : ℝ) with hP
  have hP₀ : 0 ≤ P := bitMean_nonneg (rates_nonneg _) fun _ ↦ Nat.cast_nonneg _
  set b := 400 * √(n / (β * M)) + 16 * (R' / N) + 8 * meager K R M' R' M with hb
  have hPle : P ≤ N * n * b := by
    have h₁ : P ≤ ∑ e ∈ middle N n, prob (rate K N)
        (fun ω ↦ Apart (interval N) M (openBonds ω) e) + 8 * n * ∑ x : Fin N, prob (rate K N)
          (fun ω ↦ x ∈ rich R M' ω ∧ size (interval N) (openBonds ω) x < M) := by
      simp only [prob]
      rw [← bitMean_sum, ← bitMean_sum, ← bitMean_const_mul, ← bitMean_add]
      refine bitMean_le (rates_nonneg _) fun ω ↦ (card_split_le _ _ n M).trans_eq ?_
      congr!
    have h₂ := sum_apart_le (N := N) hL hLn hβ hβn hM hK hnM
    have h₃ := sum_meager_le (N := N) (n := M') (M := M) (K := K) hRR
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ 8 * n)
    refine h₁.trans ((add_le_add h₂ h₄).trans_eq ?_)
    rw [hb]
    field_simp
    ring
  have h₁ (o : ℕ) (ho : o ∈ s) : away K R M' W n ≤ bitMean (fun e ↦ (rate K N e : ℝ))
      (fun ω ↦ (#(across (openBonds ω) (rich R M' ω) o n) : ℝ)) / (ν * n ^ 2) + Q := by
    obtain ⟨h₁, h₂⟩ := hs' ho
    refine (away_le_mean_loss hNW h₁ (by omega)).trans ?_
    refine le_trans ?_ (add_le_add_right (hQ (o + 2 * n) (by omega) (by omega)) _)
    rw [prob, div_eq_inv_mul, ← bitMean_const_mul, ← bitMean_add]
    refine bitMean_le (rates_nonneg _) fun ω ↦ (loss_le_across hn hν o).trans_eq ?_
    rw [div_eq_inv_mul]
  have h₂ : #s * away K R M' W n ≤ n * P / (ν * n ^ 2) + #s * Q := by
    have h₃ := sum_le_sum h₁
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div,
      ← bitMean_sum] at h₃
    refine h₃.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [hP, ← bitMean_const_mul]
    refine bitMean_le (rates_nonneg _) fun ω ↦ ?_
    exact_mod_cast sum_across_le (A := openBonds ω) (F := rich R M' ω) (n := n) s
  have hs₀ : (0 : ℝ) < #s := by linarith [half_pos hN']
  refine le_of_mul_le_mul_left (h₂.trans ?_) hs₀
  rw [mul_add]
  refine add_le_add_left ?_ _
  have hb₀ : 0 ≤ b := by
    have := meager_nonneg K R M' R' M
    positivity
  calc n * P / (ν * n ^ 2) ≤ n * (N * n * b) / (ν * n ^ 2) := by gcongr
    _ = N / 2 * (2 / ν * b) := by
        field_simp
    _ ≤ #s * (2 / ν * b) := by gcongr

end Chain
end StatMech.Excess
