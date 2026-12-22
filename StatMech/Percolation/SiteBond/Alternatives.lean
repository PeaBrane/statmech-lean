module

public import StatMech.Percolation.SiteBond.Blocks
public import StatMech.Percolation.SiteBond.Sums

/-!
# When a large block fails

If `block x (C * K)` is not good, then two disjoint sub-blocks are bad, or there is a first bad
sub-block `i` far from both ends, all others except possibly `i + 1` are good, and no pair is open
between the large components to the left and to the right of the gap. In the second case the
distances between these components give the exponent `doubleSum`.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.SiteBond

variable {η : Sym2 ℤ → Bool} {B : Finset ℤ} {x : ℤ} {t t' : ℝ} {C K i s₀ : ℕ}

/-- Large components in every second sub-block to the left of the sub-block `i`. -/
def leftBigs (η : Sym2 ℤ → Bool) (x : ℤ) (K : ℕ) (t : ℝ) (i : ℕ) : Finset ℤ :=
  bigs η x K t (fun b ↦ i - 1 - 2 * b) ((i + 1) / 2)

/-- Large components in every second sub-block to the right of the sub-block `i + 1`. -/
def rightBigs (η : Sym2 ℤ → Bool) (x : ℤ) (K : ℕ) (t : ℝ) (C i : ℕ) : Finset ℤ :=
  bigs η x K t (fun c ↦ i + 2 + 2 * c) ((2 * C - 2 - i) / 2)

theorem lt_of_mem_leftBigs {u : ℤ} (hu : u ∈ leftBigs η x K t i) : u < x + (i + 1) * K := by
  obtain ⟨b, hb, h⟩ := mem_bigs.mp hu
  have h1 := (mem_block.mp (big_subset h)).2
  have h2 : ((i - 1 - 2 * b : ℕ) + 2 : ℤ) * K ≤ (i + 1) * K := by
    exact_mod_cast Nat.mul_le_mul_right K (show i - 1 - 2 * b + 2 ≤ i + 1 by omega)
  linarith

theorem le_of_mem_rightBigs {v : ℤ} (hv : v ∈ rightBigs η x K t C i) : x + (i + 2) * K ≤ v := by
  obtain ⟨c, -, h⟩ := mem_bigs.mp hv
  have h1 := (mem_block.mp (big_subset h)).1
  have h2 : ((i : ℤ) + 2) * K ≤ (i + 2 + 2 * c : ℕ) * K := by
    exact_mod_cast Nat.mul_le_mul_right K (show i + 2 ≤ i + 2 + 2 * c by omega)
  linarith

private theorem conn_bigs {lo hi n : ℕ} {f : ℕ → ℕ} (ht : 3 * (K : ℝ) < 2 * t)
    (hg : ∀ j, lo ≤ j → j ≤ hi → Good η (sub x K j) t)
    (hB : ∀ j, lo ≤ j → j ≤ hi → sub x K j ⊆ B) (hf : ∀ k < n, lo ≤ f k ∧ f k ≤ hi) {y z : ℤ}
    (hy : y ∈ bigs η x K t f n) (hz : z ∈ bigs η x K t f n) : Conn η B y z := by
  obtain ⟨k, hk, hy⟩ := mem_bigs.mp hy
  obtain ⟨l, hl, hz⟩ := mem_bigs.mp hz
  obtain ⟨h1, h2⟩ := hf k hk
  obtain ⟨h3, h4⟩ := hf l hl
  rcases le_total (f k) (f l) with h | h
  · exact conn_run h ht (fun j a b ↦ hg j (by omega) (by omega))
      (fun j a b ↦ hB j (by omega) (by omega)) hy hz
  · exact (conn_run h ht (fun j a b ↦ hg j (by omega) (by omega))
      (fun j a b ↦ hB j (by omega) (by omega)) hz hy).symm

private theorem bigs_subset {lo hi n : ℕ} {f : ℕ → ℕ}
    (hB : ∀ j, lo ≤ j → j ≤ hi → sub x K j ⊆ B) (hf : ∀ k < n, lo ≤ f k ∧ f k ≤ hi) :
    bigs η x K t f n ⊆ B := fun y hy ↦ by
  obtain ⟨k, hk, hy⟩ := mem_bigs.mp hy
  exact hB _ (hf k hk).1 (hf k hk).2 (big_subset hy)

private theorem good_of_bigs {lo hi n : ℕ} {f : ℕ → ℕ} (ht : 3 * (K : ℝ) < 2 * t)
    (hg : ∀ j, lo ≤ j → j ≤ hi → Good η (sub x K j) t)
    (hB : ∀ j, lo ≤ j → j ≤ hi → sub x K j ⊆ B) (hf : ∀ k < n, lo ≤ f k ∧ f k ≤ hi)
    (hsep : ∀ k < n, ∀ l < n, k ≠ l → f k + 2 ≤ f l ∨ f l + 2 ≤ f k) (hn : 0 < n)
    (ht' : t' ≤ n * t) : Good η B t' := by
  obtain ⟨v, hv⟩ := hg (f 0) (hf 0 hn).1 (hf 0 hn).2
  have hv' : v ∈ bigs η x K t f n := mem_bigs.mpr ⟨0, hn, hv⟩
  exact ⟨v, mem_big_of_connected (bigs_subset hB hf)
    (ht'.trans (le_card_bigs hsep fun k hk ↦ hg _ (hf k hk).1 (hf k hk).2)) hv'
    fun u hu ↦ conn_bigs ht hg hB hf hv' hu⟩

private theorem left_index {k : ℕ} (hk : k < (i + 1) / 2) :
    0 ≤ i - 1 - 2 * k ∧ i - 1 - 2 * k ≤ i - 1 := by omega

private theorem left_sep (k : ℕ) (hk : k < (i + 1) / 2) (l : ℕ) (hl : l < (i + 1) / 2)
    (h : k ≠ l) : i - 1 - 2 * k + 2 ≤ i - 1 - 2 * l ∨ i - 1 - 2 * l + 2 ≤ i - 1 - 2 * k := by omega

private theorem right_index {k : ℕ} (hk : k < (2 * C - 2 - i) / 2) :
    i + 2 ≤ i + 2 + 2 * k ∧ i + 2 + 2 * k ≤ 2 * C - 2 := by omega

private theorem right_sep (k : ℕ) (_ : k < (2 * C - 2 - i) / 2) (l : ℕ)
    (_ : l < (2 * C - 2 - i) / 2) (h : k ≠ l) :
    i + 2 + 2 * k + 2 ≤ i + 2 + 2 * l ∨ i + 2 + 2 * l + 2 ≤ i + 2 + 2 * k := by omega

/-- The large components on the left and on the right have `t` points per sub-block used. -/
theorem le_card_left (hg : ∀ j < i, Good η (sub x K j) t) :
    ((i + 1) / 2 : ℕ) * t ≤ (leftBigs η x K t i).card :=
  le_card_bigs left_sep fun k hk ↦ hg _ (by omega)

theorem le_card_right (hg : ∀ j, i + 2 ≤ j → j + 2 ≤ 2 * C → Good η (sub x K j) t) :
    ((2 * C - 2 - i) / 2 : ℕ) * t ≤ (rightBigs η x K t C i).card :=
  le_card_bigs right_sep fun k hk ↦ hg _ (by omega) (by omega)

/-- All sub-blocks good: a point in the large component of the first sub-block lies in the large
component of the whole block. -/
theorem mem_big_of_all_good (ht : 3 * (K : ℝ) < 2 * t) (ht' : t' ≤ C * t)
    (hg : ∀ j, j + 2 ≤ 2 * C → Good η (sub x K j) t) (hC : 1 ≤ C) {v : ℤ}
    (hv : v ∈ big η (block x K) t) : v ∈ big η (block x (C * K)) t' := by
  have hf : ∀ k < C, 0 ≤ 2 * k ∧ 2 * k ≤ 2 * C - 2 := by omega
  have hB : ∀ j, 0 ≤ j → j ≤ 2 * C - 2 → sub x K j ⊆ block x (C * K) :=
    fun j _ h ↦ sub_subset (by omega)
  have hg' : ∀ j, 0 ≤ j → j ≤ 2 * C - 2 → Good η (sub x K j) t := fun j _ h ↦ hg j (by omega)
  have hv' : v ∈ bigs η x K t (fun k ↦ 2 * k) C :=
    mem_bigs.mpr ⟨0, hC, by simpa [sub] using hv⟩
  exact mem_big_of_connected (bigs_subset hB hf)
    (ht'.trans (le_card_bigs (by omega) fun k hk ↦ hg' _ (hf k hk).1 (hf k hk).2)) hv'
    fun u hu ↦ conn_bigs ht hg' hB hf hv' hu

/-- The two ways in which a large block can fail to be good. -/
theorem alternatives (hK : 1 ≤ K) (ht : 3 * (K : ℝ) < 2 * t) (hs : 1 ≤ s₀) (hC : s₀ < C)
    (ht' : t' ≤ ((C : ℝ) - s₀) * t) (h : ¬ Good η (block x (C * K)) t') :
    (∃ j k, j + 2 ≤ k ∧ k + 2 ≤ 2 * C ∧ ¬ Good η (sub x K j) t ∧ ¬ Good η (sub x K k) t) ∨
    ∃ i, i + 2 ≤ 2 * C ∧ s₀ ≤ (i + 1) / 2 ∧ s₀ ≤ (2 * C - 2 - i) / 2 ∧
      ¬ Good η (sub x K i) t ∧
      (∀ j, j + 2 ≤ 2 * C → j ≠ i → j ≠ i + 1 → Good η (sub x K j) t) ∧
      ∀ u ∈ leftBigs η x K t i, ∀ v ∈ rightBigs η x K t C i, η s(u, v) = false := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ht1 : 1 < t := by linarith
  have hlarge {n : ℕ} (hn : C ≤ n + s₀) : t' ≤ n * t := by
    refine ht'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : (C : ℝ) ≤ n + s₀ := by exact_mod_cast hn
    linarith
  have hB : ∀ j, j + 2 ≤ 2 * C → sub x K j ⊆ block x (C * K) := fun j hj ↦ sub_subset hj
  by_cases hp : ∃ j k, j + 2 ≤ k ∧ k + 2 ≤ 2 * C ∧ ¬ Good η (sub x K j) t ∧
      ¬ Good η (sub x K k) t
  · exact Or.inl hp
  refine Or.inr ?_
  by_cases hbad : ∃ i, i + 2 ≤ 2 * C ∧ ¬ Good η (sub x K i) t
  swap
  · push Not at hbad
    exact absurd (good_of_bigs (lo := 0) (hi := 2 * C - 2) (n := C) (f := fun k ↦ 2 * k) ht
      (fun j _ hj ↦ hbad j (by omega)) (fun j _ hj ↦ hB j (by omega)) (by omega) (by omega)
      (by omega) (hlarge (by omega))) h
  let i := Nat.find hbad
  obtain ⟨hi, hbi⟩ : i + 2 ≤ 2 * C ∧ ¬ Good η (sub x K i) t := Nat.find_spec hbad
  have hmin : ∀ j < i, Good η (sub x K j) t := fun j hj ↦ by
    by_contra hn
    exact Nat.find_min hbad hj ⟨by omega, hn⟩
  have hlate : ∀ j, i + 2 ≤ j → j + 2 ≤ 2 * C → Good η (sub x K j) t := fun j h1 h2 ↦ by
    by_contra hn
    exact hp ⟨i, j, h1, h2, hbi, hn⟩
  clear_value i
  have hleft (hs' : 0 < (i + 1) / 2) (hn : C ≤ (i + 1) / 2 + s₀) : False :=
    h (good_of_bigs (lo := 0) (hi := i - 1) ht (fun j _ hj ↦ hmin j (by omega))
      (fun j _ hj ↦ hB j (by omega)) (fun k hk ↦ left_index hk) left_sep hs' (hlarge hn))
  have hright (hs' : 0 < (2 * C - 2 - i) / 2) (hn : C ≤ (2 * C - 2 - i) / 2 + s₀) : False :=
    h (good_of_bigs (lo := i + 2) (hi := 2 * C - 2) ht (fun j h1 hj ↦ hlate j h1 (by omega))
      (fun j _ hj ↦ hB j (by omega)) (fun k hk ↦ right_index hk) right_sep hs' (hlarge hn))
  have h1 : s₀ ≤ (i + 1) / 2 := by
    by_contra hn
    exact hright (by omega) (by omega)
  have h2 : s₀ ≤ (2 * C - 2 - i) / 2 := by
    by_contra hn
    exact hleft (by omega) (by omega)
  refine ⟨i, hi, h1, h2, hbi, fun j hj hji hji' ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rcases lt_or_ge j i with hlt | hge
    · exact hmin j hlt
    · exact hlate j (by omega) hj
  by_contra hopen
  have hopen : η s(u, v) = true := by simpa using hopen
  have hltr {u v : ℤ} (hu : u ∈ leftBigs η x K t i) (hv : v ∈ rightBigs η x K t C i) : u < v := by
    have h3 := lt_of_mem_leftBigs hu
    have h4 := le_of_mem_rightBigs hv
    have h5 : (0 : ℤ) ≤ K := by positivity
    linarith
  have hpres {w : ℤ} {f : ℕ → ℕ} {n : ℕ} (hw : w ∈ bigs η x K t f n) : η s(w, w) = true := by
    obtain ⟨k, -, hw⟩ := mem_bigs.mp hw
    exact present_of_mem_big ht1 hw
  have hLB : leftBigs η x K t i ⊆ block x (C * K) :=
    bigs_subset (lo := 0) (hi := i - 1) (fun j _ hj ↦ hB j (by omega)) fun k hk ↦ left_index hk
  have hRB : rightBigs η x K t C i ⊆ block x (C * K) :=
    bigs_subset (lo := i + 2) (hi := 2 * C - 2) (fun j _ hj ↦ hB j (by omega))
      fun k hk ↦ right_index hk
  have hLc {w : ℤ} (hw : w ∈ leftBigs η x K t i) : Conn η (block x (C * K)) u w :=
    conn_bigs (lo := 0) (hi := i - 1) ht (fun j _ hj ↦ hmin j (by omega))
      (fun j _ hj ↦ hB j (by omega)) (fun k hk ↦ left_index hk) hu hw
  have hRc {w : ℤ} (hw : w ∈ rightBigs η x K t C i) : Conn η (block x (C * K)) v w :=
    conn_bigs (lo := i + 2) (hi := 2 * C - 2) ht (fun j h1 hj ↦ hlate j h1 (by omega))
      (fun j _ hj ↦ hB j (by omega)) (fun k hk ↦ right_index hk) hv hw
  have huv : Conn η (block x (C * K)) u v :=
    .single ⟨hLB hu, hRB hv, (hltr hu hv).ne, hpres hu, hpres hv, hopen⟩
  have hdis : Disjoint (leftBigs η x K t i) (rightBigs η x K t C i) :=
    disjoint_left.mpr fun w hw hw' ↦ (hltr hw hw').false
  refine h ⟨u, mem_big_of_connected (union_subset hLB hRB) ?_ (mem_union_left _ hu) fun w hw ↦ ?_⟩
  · rw [card_union_of_disjoint hdis]
    push_cast
    have h3 := le_card_left hmin
    have h4 := le_card_right hlate
    have h5 := hlarge (n := (i + 1) / 2 + (2 * C - 2 - i) / 2) (by omega)
    push_cast at h3 h4 h5 ⊢
    linarith
  · rcases mem_union.mp hw with hw | hw
    · exact hLc hw
    · exact huv.trans (hRc hw)

/-! ### The exponent -/

private theorem sum_blocks_le {n m m' : ℕ} (hm : n ≤ m) (hm' : n ≤ m') {X Y : ℕ → Finset ℤ}
    (hX : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint X)
    (hY : ((range m' : Finset ℕ) : Set ℕ).PairwiseDisjoint Y) {w : ℤ → ℤ → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {c : ℕ → ℕ → ℝ} (hc : ∀ b < n, ∀ d < n, 0 ≤ c b d)
    (hcw : ∀ b < n, ∀ d < n, ∀ u ∈ X b, ∀ v ∈ Y d, c b d ≤ w u v) (ht : 0 ≤ t)
    (hXt : ∀ b < n, t ≤ (X b).card) (hYt : ∀ d < n, t ≤ (Y d).card) :
    ∑ b ∈ range n, ∑ d ∈ range n, t ^ 2 * c b d ≤
      ∑ u ∈ (range m).biUnion X, ∑ v ∈ (range m').biUnion Y, w u v := by
  rw [sum_biUnion hX]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    fun b _ _ ↦ sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hw u v)
  refine sum_le_sum fun b hb ↦ ?_
  have hb := mem_range.mp hb
  rw [sum_comm, sum_biUnion hY]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hm')
    fun d _ _ ↦ sum_nonneg fun v _ ↦ sum_nonneg fun u _ ↦ hw u v)
  refine sum_le_sum fun d hd ↦ ?_
  have hd := mem_range.mp hd
  calc t ^ 2 * c b d ≤ (Y d).card * ((X b).card * c b d) := by
        rw [← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hYt d hd) (hXt b hb) ht (Nat.cast_nonneg _)) (hc b hb d hd)
    _ = ∑ v ∈ Y d, ∑ u ∈ X b, c b d := by simp
    _ ≤ _ := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦ hcw b hb d hd u hu v hv

/-- The inverse-square weights between the two sides add up to at least `τ ^ 2 * doubleSum n`,
independently of the block length `K`. -/
theorem le_sum_weights {τ : ℝ} (hK : 1 ≤ K) (hτ : 0 ≤ τ) {n : ℕ} (hn : n ≤ (i + 1) / 2)
    (hn' : n ≤ (2 * C - 2 - i) / 2) (hg : ∀ j < i, Good η (sub x K j) (2 * τ * K))
    (hg' : ∀ j, i + 2 ≤ j → j + 2 ≤ 2 * C → Good η (sub x K j) (2 * τ * K)) :
    τ ^ 2 * doubleSum n ≤ ∑ u ∈ leftBigs η x K (2 * τ * K) i,
      ∑ v ∈ rightBigs η x K (2 * τ * K) C i, 1 / (|(u : ℝ) - v| + 1) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine le_trans ?_ (sum_blocks_le (t := 2 * τ * K)
    (c := fun b d ↦ 1 / ((2 * (b : ℝ) + 2 * d + 5) * K) ^ 2) hn hn'
    (pairwise_disjoint_big left_sep) (pairwise_disjoint_big right_sep)
    (fun u v ↦ by positivity) (fun b _ d _ ↦ by positivity) (fun b hb d hd u hu v hv ↦ ?_)
    (by positivity) (fun b hb ↦ (hg _ (by omega)).le_card)
    (fun d hd ↦ (hg' _ (by omega) (by omega)).le_card))
  · rw [doubleSum, mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ ↦ ?_
    have h1 : (2 * τ * K) ^ 2 * (1 / ((2 * (b : ℝ) + 2 * d + 5) * K) ^ 2) =
        τ ^ 2 * (1 / ((b : ℝ) + d + 5 / 2) ^ 2) := by field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have h1 := (mem_block.mp (big_subset hu)).1
    have h2 := (mem_block.mp (big_subset hv)).2
    have h3 : ((i - 1 - 2 * b : ℕ) : ℤ) = i - 1 - 2 * b := by omega
    have h4 : u < v := by
      have := lt_of_mem_leftBigs (mem_bigs.mpr ⟨b, by omega, hu⟩)
      have := le_of_mem_rightBigs (C := C) (mem_bigs.mpr ⟨d, by omega, hv⟩)
      have : (0 : ℤ) ≤ K := by positivity
      linarith
    rw [h3] at h1
    push_cast at h2
    have h5 : v - u + 1 ≤ (2 * b + 2 * d + 5) * K := by linarith
    have h6 : (v : ℝ) - u + 1 ≤ (2 * b + 2 * d + 5) * K := by exact_mod_cast h5
    have h7 : (u : ℝ) < v := by exact_mod_cast h4
    have h8 : |(u : ℝ) - v| = v - u := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    rw [h8]
    exact one_div_le_one_div_of_le (by have := sub_pos.mpr h7; positivity)
      (pow_le_pow_left₀ (by linarith) h6 2)

end StatMech.SiteBond
