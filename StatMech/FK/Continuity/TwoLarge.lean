module

public import StatMech.FK.Continuity.Order
public import Mathlib.Analysis.Real.Sqrt

/-!
# Two large clusters in one tile

On a finite graph with disjoint connected tiles, the sum over all tiles of the probability that two
distinct clusters with at least `n` vertices meet the tile is of order `1 / √n` times the number of
vertices. This is Lemma 3.1 of W. Wu and S. Yang (arXiv:2612.37386), who follow Aizenman, Kesten and
Newman, and Hutchcroft. Their lemma concerns one tile in an infinite-volume measure that is invariant
under translations. Here the graph is finite, the sum runs over all tiles, and no invariance is
needed. The event for a tile is that all edges of a given connecting set are open. Opening these
edges merges all clusters that meet the tile, and this replaces the conditional FKG inequality.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-! ## Sums over the number of tiles -/

theorem sum_Ico_inv {M K : ℕ} (hM : 0 < M) (h : M ≤ K) :
    ∑ k ∈ Ico M K, ((k * (k + 1) : ℕ) : ℝ)⁻¹ + (K : ℝ)⁻¹ = (M : ℝ)⁻¹ := by
  induction K, h using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, zero_add]
  | succ K h ih =>
    have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (hM.trans_le h)
    rw [sum_Ico_succ_top h, ← ih, add_assoc, add_right_inj]
    push_cast
    field_simp
    ring

theorem sum_Ico_sqrt_le {n K : ℕ} (hn : 0 < n) (h : n ≤ K) :
    ∑ k ∈ Ico n K, ((k * (k + 1) : ℕ) : ℝ)⁻¹ * √k + 2 / √K ≤ 2 / √n := by
  induction K, h using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, zero_add]
  | succ K h ih =>
    refine le_trans ?_ ih
    have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (hn.trans_le h)
    rw [sum_Ico_succ_top h, add_assoc]
    refine add_le_add_right ?_ _
    push_cast
    set s := √(K : ℝ)
    set u := √((K : ℝ) + 1)
    have hs : 0 < s := Real.sqrt_pos.mpr hK
    have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = K := Real.sq_sqrt hK.le
    have hu2 : u ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
    rw [← hu2, ← hs2]
    have e : (s ^ 2 * u ^ 2)⁻¹ * s + 2 / u = (1 + 2 * s * u) / (s * u ^ 2) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hs]
    have : 1 + 2 * s * u ≤ 2 * u ^ 2 := by nlinarith [sq_nonneg (u - s)]
    nlinarith

section Tiles
variable {V E ι : Type*} [Fintype V] {G : Network V E} {H : ι → Finset V} {T : ι → Finset E}
  {A : Finset E} {v : E → ℝ} {q : ℝ}

/-! ## The weight of the clusters that meet a tile -/

/-- The share of a vertex in the weight `min (|C| / n) 1` of its cluster `C`. -/
def share (G : Network V E) (n : ℕ) (A : Finset E) (z : V) : ℝ := (max n #(G.cluster A z) : ℕ)⁻¹

/-- The weight of all clusters that meet the tile `H i`. -/
def tileWeight (G : Network V E) (H : ι → Finset V) (n : ℕ) (i : ι) (A : Finset E) : ℝ :=
  ∑ z with G.Met H A z i, G.share n A z

theorem share_nonneg (n : ℕ) (A : Finset E) (z : V) : 0 ≤ G.share n A z :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

/-- A large cluster has weight one. -/
theorem sum_share_eq {n : ℕ} {x : V} (h : n ≤ #(G.cluster A x)) :
    ∑ z ∈ G.cluster A x, G.share n A z = 1 := by
  have hpos : (0 : ℝ) < #(G.cluster A x) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨x, (G.isCells A).self x⟩)
  have : ∀ z ∈ G.cluster A x, G.share n A z = (#(G.cluster A x) : ℝ)⁻¹ := fun z hz ↦ by
    rw [share, ← cluster_eq (mem_cluster.mp hz), max_eq_right h]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

section Merge
variable {i : ι} (hT : ∀ e ∈ T i, G.src e ∈ H i ∧ G.dst e ∈ H i)
include hT

theorem met_union_iff {z : V} : G.Met H (A ∪ T i) z i ↔ G.Met H A z i := by
  constructor
  · refine fun h ↦ (h.congr fun e he ↦ ?_).1
    exact ⟨fun h ↦ (mem_union.mp h).resolve_right fun h' ↦ he (hT e h'), mem_union_left _⟩
  · exact fun ⟨x, hx, hl⟩ ↦ ⟨x, hx, G.linked_mono _ subset_union_left hl⟩

variable (hc : ∀ x ∈ H i, ∀ y ∈ H i, G.Linked (T i) x y)
include hc

/-- After the edges of the tile are opened, one cluster meets the tile. -/
theorem cluster_union {z : V} (hz : G.Met H A z i) :
    G.cluster (A ∪ T i) z = ({y | G.Met H A y i} : Finset V) := by
  obtain ⟨x, hx, hl⟩ := (met_union_iff hT).mpr hz
  ext y
  rw [mem_cluster, mem_filter]
  constructor
  · exact fun hy ↦ ⟨mem_univ y, (met_union_iff hT).mp ⟨x, hx, (Eq.symm hy).trans hl⟩⟩
  · rintro ⟨-, hy⟩
    obtain ⟨w, hw, hyw⟩ := (met_union_iff hT).mpr hy
    exact hl.trans ((G.linked_mono _ subset_union_right (hc x hx w hw)).trans (Eq.symm hyw))

theorem tileWeight_union (n : ℕ) : G.tileWeight H n i (A ∪ T i) =
    ∑ z with G.Met H A z i, ((max n #{y | G.Met H A y i} : ℕ) : ℝ)⁻¹ := by
  simp only [tileWeight, met_union_iff hT]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [share, cluster_union hT hc (mem_filter.mp hz).2]

theorem tileWeight_union_le (n : ℕ) :
    G.tileWeight H n i (A ∪ T i) ≤ G.tileWeight H n i A := by
  rw [tileWeight_union hT hc]
  refine sum_le_sum fun z hz ↦ ?_
  have hsub : G.cluster A z ⊆ ({y | G.Met H A y i} : Finset V) := by
    rw [← cluster_union hT hc (mem_filter.mp hz).2]
    exact fun y hy ↦ mem_cluster.mpr (G.linked_mono _ subset_union_left (mem_cluster.mp hy))
  have hpos : 0 < #(G.cluster A z) := card_pos.mpr ⟨z, (G.isCells A).self z⟩
  exact inv_anti₀ (Nat.cast_pos.mpr (lt_max_of_lt_right hpos))
    (Nat.cast_le.mpr (max_le_max le_rfl (card_le_card hsub)))

theorem tileWeight_union_le_one {n : ℕ} (hn : 0 < n) : G.tileWeight H n i (A ∪ T i) ≤ 1 := by
  rw [tileWeight_union hT hc, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact (div_le_one (Nat.cast_pos.mpr (lt_max_of_lt_left hn))).mpr
    (Nat.cast_le.mpr (le_max_right _ _))

/-- If two large clusters meet the tile, then opening its edges removes at least one unit of
weight. -/
theorem indicator_le_tileWeight {n : ℕ} (hn : 0 < n) :
    (if G.TwoLarge (fun _ ↦ 1) n (H i) (H i) A then (1 : ℝ) else 0) ≤
      G.tileWeight H n i A - G.tileWeight H n i (A ∪ T i) := by
  have hle := tileWeight_union_le (A := A) hT hc n
  split_ifs with h
  swap
  · linarith
  have hone := tileWeight_union_le_one (A := A) hT hc hn
  obtain ⟨x, hx, y, hy, hxl, hyl, hxy⟩ := h
  have hlarge : ∀ {x}, G.Large (fun _ ↦ 1) n A x → n ≤ #(G.cluster A x) := fun {x} h ↦ by
    have h : (n : ℝ) ≤ ∑ y with G.Linked A x y, (1 : ℝ) := h
    rw [sum_const, nsmul_eq_mul, mul_one] at h
    exact Nat.cast_le.mp h
  have hdis : Disjoint (G.cluster A x) (G.cluster A y) := Finset.disjoint_left.mpr fun z hz hz' ↦
    hxy ((mem_cluster.mp hz).trans (Eq.symm (mem_cluster.mp hz')))
  have hsub : ∀ x ∈ H i, G.cluster A x ⊆ ({y | G.Met H A y i} : Finset V) := fun x hx z hz ↦
    mem_filter.mpr ⟨mem_univ z, x, hx, Eq.symm (mem_cluster.mp hz)⟩
  have h₂ : 2 ≤ G.tileWeight H n i A := by
    calc (2 : ℝ) = ∑ z ∈ G.cluster A x ∪ G.cluster A y, G.share n A z := by
          rw [sum_union hdis, sum_share_eq (hlarge hxl), sum_share_eq (hlarge hyl)]
          norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset (hsub x hx) (hsub y hy))
          fun z _ _ ↦ share_nonneg n A z
  linarith

end Merge

variable [Fintype ι] [Fintype E]

theorem expect_sum {Ω κ : Type*} [Fintype Ω] (μ : Weight Ω) (s : Finset κ) (f : κ → Ω → ℝ) :
    μ.expect (fun ω ↦ ∑ k ∈ s, f k ω) = ∑ k ∈ s, μ.expect (f k) := by
  unfold Weight.expect
  simp only [smul_eq_mul, mul_sum]
  exact sum_comm

/-- The mean of an absolute value, from the second moment. -/
theorem expect_abs_le {Ω : Type*} [Fintype Ω] (μ : Weight Ω) {f : Ω → ℝ} {k : ℕ} (hk : 0 < k)
    (h : μ.expect (fun ω ↦ f ω ^ 2) ≤ k) : μ.expect (fun ω ↦ |f ω|) ≤ √k := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hs2 : √(k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hpt : ∀ ω, |f ω| ≤ (2 * √(k : ℝ))⁻¹ • f ω ^ 2 + √k / 2 := by
    intro ω
    have h₁ := sq_nonneg (|f ω| - √k)
    rw [smul_eq_mul, ← sq_abs (f ω), ← sub_nonneg]
    have : (2 * √(k : ℝ))⁻¹ * |f ω| ^ 2 + √k / 2 - |f ω| =
        (2 * √(k : ℝ))⁻¹ * (|f ω| - √k) ^ 2 := by
      field_simp
      ring
    rw [this]
    positivity
  refine (μ.expect_mono hpt).trans ?_
  rw [Weight.expect_add, Weight.expect_const, Weight.expect_smul, smul_eq_mul]
  calc (2 * √(k : ℝ))⁻¹ * μ.expect (fun ω ↦ f ω ^ 2) + √k / 2
      ≤ (2 * √(k : ℝ))⁻¹ * k + √k / 2 := by gcongr
    _ = √k := by
        nth_rewrite 2 [← hs2]
        field_simp
        ring

variable [LinearOrder ι]

omit [Fintype E] in
/-- The cluster of `z` meets at most as many disjoint tiles as it has vertices. -/
theorem card_met_le (hH : Pairwise fun i j ↦ Disjoint (H i) (H j)) (z : V) :
    #{i | G.Met H A z i} ≤ #(G.cluster A z) := by
  have h : ∀ i, ∃ x, G.Met H A z i → x ∈ H i ∧ G.Linked A z x := fun i ↦ by
    by_cases hi : G.Met H A z i
    · obtain ⟨x, hx⟩ := hi
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨z, fun h ↦ absurd h hi⟩
  choose f hf using h
  refine card_le_card_of_injOn f (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_
  · exact mem_coe.mpr (mem_cluster.mpr (hf i (mem_filter.mp (mem_coe.mp hi)).2).2)
  · by_contra hne
    have hi := (hf i (mem_filter.mp (mem_coe.mp hi)).2).1
    have hj := (hf j (mem_filter.mp (mem_coe.mp hj)).2).1
    exact Finset.disjoint_left.mp (hH hne) hi (hij ▸ hj)

/-- The excesses of all tiles that the cluster of `z` meets, times the share of `z`. -/
theorem expect_share_mul_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    (hH : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hT : ∀ i, ∀ e ∈ T i, G.src e ∈ H i ∧ G.dst e ∈ H i) (z : V) {n : ℕ} (hn : 0 < n) :
    (G.fk v hv q (zero_lt_one.trans_le hq)).expect
      (fun A ↦ G.share n A z * ∑ i with G.Met H A z i, G.excess v q (T i) A) ≤ 2 / √n := by
  have hq₀ := zero_lt_one.trans_le hq
  set μ := G.fk v hv q hq₀
  let S : ℕ → Finset E → ℝ := fun k A ↦ ∑ i ∈ G.first H A z k, G.excess v q (T i) A
  set K := max n (Fintype.card V)
  have hnK : n ≤ K := le_max_left _ _
  have hK : 0 < K := hn.trans_le hnK
  have hpt : ∀ A, G.share n A z * ∑ i with G.Met H A z i, G.excess v q (T i) A ≤
      ∑ k ∈ Ico n K, ((k * (k + 1) : ℕ) : ℝ)⁻¹ • |S k A| + (K : ℝ)⁻¹ • |S K A| := by
    intro A
    set M := max n #(G.cluster A z)
    have hMK : M ≤ K := max_le_max le_rfl (card_le_univ _)
    have hS : ∀ k, M ≤ k → S k A = ∑ i with G.Met H A z i, G.excess v q (T i) A := fun k hk ↦ by
      change ∑ i ∈ G.first H A z k, _ = _
      rw [first_eq ((card_met_le hH z).trans ((le_max_right _ _).trans hk))]
    set s := ∑ i with G.Met H A z i, G.excess v q (T i) A
    calc G.share n A z * s ≤ (M : ℝ)⁻¹ * |s| :=
          mul_le_mul_of_nonneg_left (le_abs_self s) (share_nonneg n A z)
      _ = ∑ k ∈ Ico M K, ((k * (k + 1) : ℕ) : ℝ)⁻¹ • |S k A| + (K : ℝ)⁻¹ • |S K A| := by
          rw [← sum_Ico_inv (hn.trans_le (le_max_left _ _)) hMK, add_mul, sum_mul, hS K hMK]
          refine congrArg₂ _ (sum_congr rfl fun k hk ↦ ?_) rfl
          rw [hS k (mem_Ico.mp hk).1, smul_eq_mul]
      _ ≤ _ := by
          refine add_le_add_left (sum_le_sum_of_subset_of_nonneg
            (Ico_subset_Ico_left (le_max_left _ _)) fun k _ _ ↦ ?_) _
          exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (abs_nonneg _)
  have habs : ∀ k, 0 < k → μ.expect (fun A ↦ |S k A|) ≤ √k := fun k hk ↦
    expect_abs_le μ hk (expect_sq_first_le hv hq hH hT z k)
  refine (μ.expect_mono hpt).trans ?_
  have hsm : ∀ (a : ℝ) (k : ℕ), μ.expect (fun A ↦ a • |S k A|) = a * μ.expect fun A ↦ |S k A| :=
    fun a k ↦ μ.expect_smul a _
  rw [Weight.expect_add, expect_sum, hsm, sum_congr rfl fun k _ ↦ hsm _ k]
  refine le_trans (add_le_add (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (habs k (hn.trans_le (mem_Ico.mp hk).1)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (habs K hK) (inv_nonneg.mpr (Nat.cast_nonneg _)))) ?_
  refine le_trans (add_le_add_right ?_ _) (sum_Ico_sqrt_le hn hnK)
  have hs : 0 < √(K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hs2 : √(K : ℝ) ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  rw [← hs2, Real.sqrt_sq hs.le]
  have : (√(K : ℝ) ^ 2)⁻¹ * √K = 1 / √K := by field_simp
  rw [this]
  gcongr
  norm_num

end Tiles

section Finite
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-- **Two large clusters in one tile** (Lemma 3.1 of Wu and Yang, on a finite graph). Let `H i` be
disjoint sets of vertices, each connected by a set `T i` of edges inside it. Sum over `i` the
probability that two distinct clusters with at least `n` vertices meet `H i`, times a lower bound
for the conditional probability that all edges of `T i` are open. The sum is at most `2 / √n` times
the number of vertices. -/
theorem sum_twoLarge_le {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q) {ι : Type*}
    [Fintype ι] {H : ι → Finset V} {T : ι → Finset E}
    (hH : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hT : ∀ i, ∀ e ∈ T i, G.src e ∈ H i ∧ G.dst e ∈ H i)
    (hc : ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, G.Linked (T i) x y) {n : ℕ} (hn : 0 < n) :
    ∑ i, (∏ e ∈ T i, v e / (v e + q)) *
        chance (G.fk v hv q (zero_lt_one.trans_le hq))
          (G.TwoLarge (fun _ ↦ 1) n (H i) (H i)) ≤
      Fintype.card V * (2 / √n) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hq₀ := zero_lt_one.trans_le hq
  set μ := G.fk v hv q hq₀
  have hi : ∀ i, (∏ e ∈ T i, v e / (v e + q)) * chance μ (G.TwoLarge (fun _ ↦ 1) n (H i) (H i)) ≤
      μ.expect fun A ↦ G.excess v q (T i) A * G.tileWeight H n i A := by
    intro i
    rw [chance, ← smul_eq_mul, ← Weight.expect_smul, G.expect_excess hv hq₀]
    refine μ.expect_mono fun A ↦ ?_
    rw [smul_eq_mul]
    refine mul_le_mul (G.le_tileProb hv hq _ _) (indicator_le_tileWeight (hT i) (hc i) hn) ?_
      (G.tileProb_nonneg hv hq₀ _ _)
    split_ifs <;> norm_num
  refine (sum_le_sum fun i _ ↦ hi i).trans ?_
  have hswap : ∀ A, ∑ i, G.excess v q (T i) A * G.tileWeight H n i A =
      ∑ z, G.share n A z * ∑ i with G.Met H A z i, G.excess v q (T i) A := by
    intro A
    simp only [tileWeight, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [← expect_sum]
  simp only [hswap]
  rw [expect_sum]
  refine (sum_le_sum fun z _ ↦ expect_share_mul_le hv hq hH hT z hn).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]

end Finite

end StatMech.Network
