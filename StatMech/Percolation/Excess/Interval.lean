module

public import StatMech.Percolation.Excess.Finite

/-!
# Intervals of the line: sums over pairs and shifted intervals

A shifted copy of a shorter interval inside a longer one carries the same law. Sums over the pairs
of an interval of a function of the distance are double sums over a triangle.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess

/-! ### Sums over pairs -/

/-- Pairs at distance `d + 1` ending at `l` exist for `d < l`. -/
theorem sum_separation (f : ℕ → ℝ) (N : ℕ) :
    ∑ e : IntervalEdge N, f (separation e) = ∑ l ∈ range N, ∑ d ∈ range l, f (d + 1) := by
  have h₁ : ∑ e : IntervalEdge N, f (separation e) =
      ∑ p : Fin N × Fin N, if p.1 < p.2 then f ((p.2 : ℕ) - p.1) else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (fun p ↦ by simp) fun p : Fin N × Fin N ↦ f ((p.2 : ℕ) - p.1)).symm
  rw [h₁, Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  have h₂ : ∑ i : Fin N, (if i < l then f ((l : ℕ) - i) else 0) =
      ∑ i ∈ range N, if i < (l : ℕ) then f ((l : ℕ) - i) else 0 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < (l : ℕ) then f ((l : ℕ) - i) else 0) N
  have h₃ : (range N).filter (· < (l : ℕ)) = range l := by
    ext i
    have := l.2
    simp only [mem_filter, mem_range]
    omega
  rw [h₂, ← sum_filter, h₃, ← sum_range_reflect]
  refine sum_congr rfl fun d hd ↦ ?_
  have := mem_range.mp hd
  congr 1
  omega

/-! ### Shifted intervals -/

variable {n N : ℕ}

/-- The point `i + a` of the longer interval. -/
def shift (a : ℕ) (h : a + n ≤ N) (i : Fin n) : Fin N := ⟨i + a, by omega⟩

theorem shift_injective (a : ℕ) (h : a + n ≤ N) : (shift a h).Injective := by
  intro i j hij
  have := congrArg Fin.val hij
  simp only [shift] at this
  exact Fin.ext (by omega)

/-- The pair `{i + a, l + a}` of the longer interval. -/
def shiftEdge (a : ℕ) (h : a + n ≤ N) (e : IntervalEdge n) : IntervalEdge N :=
  ⟨(shift a h e.1.1, shift a h e.1.2), Nat.add_lt_add_right e.2 a⟩

theorem shiftEdge_injective (a : ℕ) (h : a + n ≤ N) : (shiftEdge a h).Injective := by
  intro e e' he
  have h₁ : shift a h e.1.1 = shift a h e'.1.1 := congrArg (fun b ↦ b.1.1) he
  have h₂ : shift a h e.1.2 = shift a h e'.1.2 := congrArg (fun b ↦ b.1.2) he
  exact Subtype.ext (Prod.ext (shift_injective a h h₁) (shift_injective a h h₂))

@[simp] theorem separation_shiftEdge (a : ℕ) (h : a + n ≤ N) (e : IntervalEdge n) :
    separation (shiftEdge a h e) = separation e := by
  simp only [separation, shiftEdge, shift]
  omega

/-- The configuration seen by the shorter interval. -/
def pull (a : ℕ) (h : a + n ≤ N) (ω : IntervalEdge N → Bool) (e : IntervalEdge n) : Bool :=
  ω (shiftEdge a h e)

theorem mem_openBonds_pull {a : ℕ} {h : a + n ≤ N} {ω : IntervalEdge N → Bool}
    {e : IntervalEdge n} : e ∈ openBonds (pull a h ω) ↔ shiftEdge a h e ∈ openBonds ω :=
  ⟨fun he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩,
    fun he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩⟩

/-- Translation invariance: the shorter interval sees its own law. -/
theorem bitMean_pull (K : ℕ → ℝ≥0) (a : ℕ) (h : a + n ≤ N) (F : (IntervalEdge n → Bool) → ℝ) :
    bitMean (fun e ↦ rate K N e) (fun ω ↦ F (pull a h ω)) = bitMean (fun e ↦ rate K n e) F := by
  refine (bitMean_comp (shiftEdge_injective a h) (rate K N) F).trans ?_
  simp only [rate, separation_shiftEdge]

theorem linked_pull {a : ℕ} {h : a + n ≤ N} {ω : IntervalEdge N → Bool} {x y : Fin n}
    (hxy : (interval n).Linked (openBonds (pull a h ω)) x y) :
    (interval N).Linked (openBonds ω) (shift a h x) (shift a h y) :=
  linked_map (ι := shiftEdge a h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ he ↦ mem_openBonds_pull.mp he) hxy

theorem size_pull (a : ℕ) (h : a + n ≤ N) (ω : IntervalEdge N → Bool) (x : Fin n) :
    size (interval n) (openBonds (pull a h ω)) x ≤
      size (interval N) (openBonds ω) (shift a h x) :=
  size_map (ι := shiftEdge a h) (shift_injective a h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ he ↦ mem_openBonds_pull.mp he) x

/-- Pairs of the shifted interval contribute part of a nonnegative sum over all pairs. -/
theorem sum_shiftEdge_le (a : ℕ) (h : a + n ≤ N) {F : IntervalEdge N → ℝ} (hF : ∀ e, 0 ≤ F e) :
    ∑ e : IntervalEdge n, F (shiftEdge a h e) ≤ ∑ e, F e := by
  rw [← sum_image (f := F) fun _ _ _ _ he ↦ shiftEdge_injective a h he]
  exact sum_le_univ_sum_of_nonneg hF

theorem sum_shift_le (a : ℕ) (h : a + n ≤ N) {F : Fin N → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ x : Fin n, F (shift a h x) ≤ ∑ x, F x := by
  rw [← sum_image (f := F) fun _ _ _ _ he ↦ shift_injective a h he]
  exact sum_le_univ_sum_of_nonneg hF

/-! ### Mean number of clusters -/

/-- The mean number of clusters of an interval with `N` points. -/
def meanClusters (K : ℕ → ℝ≥0) (N : ℕ) : ℝ :=
  bitMean (fun e ↦ rate K N e) fun ω ↦ ((interval N).count (openBonds ω) : ℝ)

/-- The total rate at distances `1, …, n`. -/
def reach (K : ℕ → ℝ≥0) (n : ℕ) : ℝ := ∑ d ∈ range n, (K (d + 1) : ℝ)

theorem reach_mono (K : ℕ → ℝ≥0) : Monotone (reach K) := fun _ _ h ↦
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ ↦ NNReal.coe_nonneg _

theorem intervalExcess_eq (K : ℕ → ℝ≥0) (N : ℕ) :
    intervalExcess K N = ∑ l ∈ range N, reach K l - N + meanClusters K N := by
  rw [intervalExcess, meanExcess_eq, Fintype.card_fin]
  congr 2
  exact sum_separation (fun d ↦ (K d : ℝ)) N

theorem meanClusters_le (K : ℕ → ℝ≥0) (N : ℕ) : meanClusters K N ≤ N := by
  rw [← bitMean_const (fun e ↦ (rate K N e : ℝ)) N]
  refine bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun ω ↦ Nat.cast_le.mpr ?_
  have h := (interval N).count_anti ∅ (empty_subset (openBonds ω))
  rwa [(interval N).count_empty, Fintype.card_fin] at h

theorem meanClusters_nonneg (K : ℕ → ℝ≥0) (N : ℕ) : 0 ≤ meanClusters K N :=
  bitMean_nonneg (fun _ ↦ NNReal.coe_nonneg _) fun _ ↦ Nat.cast_nonneg _

/-- Two neighboring intervals have at least as many clusters as their union. -/
theorem meanClusters_add_le (K : ℕ → ℝ≥0) (M N : ℕ) :
    meanClusters K (M + N) ≤ meanClusters K M + meanClusters K N := by
  have h₁ : 0 + M ≤ M + N := by omega
  rw [meanClusters, meanClusters, meanClusters, ← bitMean_pull K 0 h₁,
    ← bitMean_pull K M (le_refl (M + N)) fun ω ↦ ((interval N).count (openBonds ω) : ℝ),
    ← bitMean_add]
  refine bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun ω ↦ ?_
  rw [← Nat.cast_add, Nat.cast_le]
  refine count_le_add (interval (M + N)) (f₁ := shift 0 h₁) (f₂ := shift M le_rfl)
    (ι₁ := shiftEdge 0 h₁) (ι₂ := shiftEdge M le_rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun v ↦ ?_) (fun _ he ↦ mem_openBonds_pull.mp he)
    fun _ he ↦ mem_openBonds_pull.mp he
  by_cases hv : (v : ℕ) < M
  · exact .inl ⟨⟨v, hv⟩, rfl⟩
  · exact .inr ⟨⟨v - M, by omega⟩, Fin.ext (Nat.sub_add_cancel (not_lt.mp hv))⟩

/-- The mean of one bit is at most its rate. -/
theorem bitMean_bit_le {E : Type*} [Fintype E] (u : E → ℝ≥0) (e : E) :
    bitMean (fun e ↦ (u e : ℝ)) (fun ω ↦ if ω e then 1 else 0) ≤ u e := by
  have h := bitMean_comp (ι := fun _ : Unit ↦ e) (fun _ _ _ ↦ rfl) u
    fun ξ ↦ if ξ () then (1 : ℝ) else 0
  have hn : (fun _ : Unit ↦ true) ≠ fun _ ↦ false := fun h ↦ Bool.noConfusion (congrFun h ())
  refine (h.trans (sum_congr (s₂ := {fun _ ↦ true, fun _ ↦ false}) ?_ fun _ _ ↦ rfl)).trans_le ?_
  · ext ω
    cases hω : ω () <;> simp [funext_iff, hω]
  · rw [sum_pair hn]
    simpa [weight, Bond.activation] using Bond.activation_le (u e)

private theorem count_step (N : ℕ) (ω : IntervalEdge (N + 2) → Bool)
    (h₀ : 0 + (N + 1) ≤ N + 2) (h₁ : 1 + (N + 1) ≤ N + 2) (h₂ : 1 + N ≤ N + 2) :
    (interval (N + 1)).count (openBonds (pull 0 h₀ ω)) +
      (interval (N + 1)).count (openBonds (pull 1 h₁ ω)) ≤
    (interval N).count (openBonds (pull 1 h₂ ω)) + (interval (N + 2)).count (openBonds ω) +
      if ω ⟨(0, Fin.last (N + 1)), Fin.last_pos⟩ then 1 else 0 := by
  let G := interval (N + 2)
  let e₀ : IntervalEdge (N + 2) := ⟨(0, Fin.last (N + 1)), Fin.last_pos⟩
  let A := (openBonds (pull 0 h₀ ω)).image (shiftEdge 0 h₀)
  let B := (openBonds (pull 1 h₁ ω)).image (shiftEdge 1 h₁)
  let C := (openBonds (pull 1 h₂ ω)).image (shiftEdge 1 h₂)
  have hA := count_image (G := G) (shift_injective 0 h₀) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (openBonds (pull 0 h₀ ω)) (G' := interval (N + 1)) (ι := shiftEdge 0 h₀)
  have hB := count_image (G := G) (shift_injective 1 h₁) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (openBonds (pull 1 h₁ ω)) (G' := interval (N + 1)) (ι := shiftEdge 1 h₁)
  have hC := count_image (G := G) (shift_injective 1 h₂) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (openBonds (pull 1 h₂ ω)) (G' := interval N) (ι := shiftEdge 1 h₂)
  have hs := G.count_supermodular A B
  have hCAB : C ⊆ A ∩ B := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    rw [mem_openBonds_pull] at he
    refine mem_inter.mpr ⟨mem_image.mpr ⟨shiftEdge 1 (by omega) e, ?_, rfl⟩,
      mem_image.mpr ⟨shiftEdge 0 (by omega) e, ?_, rfl⟩⟩ <;> exact mem_openBonds_pull.mpr he
  have hAB : openBonds ω ⊆ insert e₀ (A ∪ B) := by
    rintro ⟨⟨i, l⟩, hil⟩ he
    have hil' : (i : ℕ) < l := hil
    by_cases hl : (l : ℕ) < N + 1
    · refine mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨⟨(⟨i, by omega⟩, ⟨l, hl⟩), hil'⟩, mem_openBonds_pull.mpr he, rfl⟩))
    by_cases hi : 0 < (i : ℕ)
    · refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨⟨(⟨i - 1, by omega⟩, ⟨l - 1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩, ?_, ?_⟩))
      · rw [mem_openBonds_pull]
        convert he using 3 <;> exact Fin.ext (Nat.sub_add_cancel (by omega))
      · refine Subtype.ext (Prod.ext ?_ ?_) <;> exact Fin.ext (Nat.sub_add_cancel (by omega))
    · refine mem_insert.mpr (.inl (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))))
      · change (i : ℕ) = 0; omega
      · change (l : ℕ) = N + 1; omega
  have h₃ : G.count (A ∩ B) ≤ G.count C := G.count_anti _ hCAB
  have h₄ : G.count (A ∪ B) ≤ G.count (openBonds ω) + if ω e₀ then 1 else 0 := by
    by_cases hω : ω e₀
    · rw [ite_eq_left hω]
      exact (count_le_insert G _ e₀).trans (Nat.add_le_add_right (G.count_anti _ hAB) 1)
    · rw [ite_eq_right hω, add_zero]
      refine G.count_anti _ fun e he ↦ (mem_insert.mp (hAB he)).resolve_left ?_
      rintro rfl
      exact hω (mem_filter.mp he).2
  simp only [Fintype.card_fin] at hA hB hC
  change G.count A + _ = _ at hA
  change G.count B + _ = _ at hB
  change G.count C + _ = _ at hC
  change _ ≤ _ + G.count (openBonds ω) + (if ω e₀ then 1 else 0)
  omega

/-- The mean number of clusters is convex in the length of the interval, up to the rate of the
longest pair. -/
theorem meanClusters_convex (K : ℕ → ℝ≥0) (N : ℕ) :
    2 * meanClusters K (N + 1) ≤ meanClusters K N + meanClusters K (N + 2) + K (N + 1) := by
  have h₀ : 0 + (N + 1) ≤ N + 2 := by omega
  have h₁ : 1 + (N + 1) ≤ N + 2 := by omega
  have h₂ : 1 + N ≤ N + 2 := by omega
  let e₀ : IntervalEdge (N + 2) := ⟨(0, Fin.last (N + 1)), Fin.last_pos⟩
  have hb := bitMean_bit_le (rate K (N + 2)) e₀
  have hr : rate K (N + 2) e₀ = K (N + 1) := rfl
  rw [hr] at hb
  have h := bitMean_le (u := fun e ↦ (rate K (N + 2) e : ℝ)) (fun _ ↦ NNReal.coe_nonneg _)
    fun ω ↦ (Nat.cast_le (α := ℝ)).mpr (count_step N ω h₀ h₁ h₂)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, bitMean_add] at h
  rw [bitMean_pull K 0 h₀ fun ω ↦ ((interval (N + 1)).count (openBonds ω) : ℝ),
    bitMean_pull K 1 h₁ fun ω ↦ ((interval (N + 1)).count (openBonds ω) : ℝ),
    bitMean_pull K 1 h₂ fun ω ↦ ((interval N).count (openBonds ω) : ℝ)] at h
  unfold meanClusters
  linarith

end StatMech.Excess
