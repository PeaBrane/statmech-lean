module

public import StatMech.FK.Continuity.Resample

/-!
# Tiles in the order of their distance from a vertex

Disjoint tiles `H i` are ordered by the length of a shortest open path from a vertex `z`. The tiles
before `H j` do not depend on the edges inside `H j`. Therefore the sum of the excesses of the
first `k` tiles has second moment at most `k`.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype V] (G : Network V E)

/-! ## Balls in the open graph -/

/-- The vertices that are joined to `z` by a path of at most `m` open edges. -/
def reach (A : Finset E) (z : V) : ℕ → Finset V
  | 0 => {z}
  | m + 1 => univ.filter fun y ↦ y ∈ reach A z m ∨ ∃ e ∈ A,
      (G.src e ∈ reach A z m ∧ G.dst e = y) ∨ (G.dst e ∈ reach A z m ∧ G.src e = y)

variable {G} {A B : Finset E} {z : V}

theorem mem_reach_succ {m : ℕ} {y : V} : y ∈ G.reach A z (m + 1) ↔ y ∈ G.reach A z m ∨ ∃ e ∈ A,
    (G.src e ∈ G.reach A z m ∧ G.dst e = y) ∨ (G.dst e ∈ G.reach A z m ∧ G.src e = y) := by
  rw [reach, mem_filter]
  exact and_iff_right (mem_univ y)

theorem reach_mono : Monotone (G.reach A z) :=
  monotone_nat_of_le_succ fun _ _ hy ↦ mem_reach_succ.mpr (.inl hy)

theorem linked_of_mem_reach {m : ℕ} : ∀ {y : V}, y ∈ G.reach A z m → G.Linked A z y := by
  induction m with
  | zero =>
    intro y hy
    rw [mem_singleton.mp hy]
    exact rfl
  | succ m ih =>
    intro y hy
    rcases mem_reach_succ.mp hy with hy | ⟨e, he, ⟨hs, rfl⟩ | ⟨hd, rfl⟩⟩
    · exact ih hy
    · exact (ih hs).trans (G.edge_linked A he)
    · exact (ih hd).trans (G.edge_linked A he).symm

theorem exists_mem_reach {y : V} (h : G.Linked A z y) : ∃ m, y ∈ G.reach A z m := by
  have := G.eq_of_compatible A (σ := fun y ↦ ∃ m, y ∈ G.reach A z m) (fun e he ↦ propext ?_) h
  · exact this.mp ⟨0, mem_singleton_self z⟩
  · constructor
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, mem_reach_succ.mpr (.inr ⟨e, he, .inl ⟨hm, rfl⟩⟩)⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, mem_reach_succ.mpr (.inr ⟨e, he, .inr ⟨hm, rfl⟩⟩)⟩

/-- Edges inside a set `F` are not used before `F` is reached. -/
theorem reach_congr {F : Finset V} (h : ∀ e, ¬ (G.src e ∈ F ∧ G.dst e ∈ F) → (e ∈ A ↔ e ∈ B))
    {a : ℕ} (ha : ∀ m < a, ∀ x ∈ F, x ∉ G.reach A z m) :
    ∀ m ≤ a, G.reach A z m = G.reach B z m := by
  intro m
  induction m with
  | zero => exact fun _ ↦ rfl
  | succ m ih =>
    intro hm
    have hF := ha m (by omega)
    ext y
    rw [mem_reach_succ, mem_reach_succ, ← ih (by omega)]
    refine or_congr_right (exists_congr fun e ↦ ?_)
    by_cases he : G.src e ∈ F ∧ G.dst e ∈ F
    · have h₁ := hF _ he.1
      have h₂ := hF _ he.2
      tauto
    · rw [h e he]

/-- A cluster with at least `m` vertices has at least `m` vertices within distance `m`. -/
theorem lt_card_reach (A : Finset E) (z : V) (m : ℕ) :
    G.reach A z m = G.cluster A z ∨ m < #(G.reach A z m) := by
  induction m with
  | zero => exact .inr (by rw [reach, card_singleton]; exact zero_lt_one)
  | succ m ih =>
    have hsub : G.reach A z m ⊆ G.reach A z (m + 1) := reach_mono (Nat.le_succ m)
    have hcl : G.reach A z (m + 1) ⊆ G.cluster A z := fun y hy ↦
      mem_cluster.mpr (linked_of_mem_reach hy)
    rcases ih with h | h
    · exact .inl (hcl.antisymm (h ▸ hsub))
    by_cases heq : G.reach A z (m + 1) = G.reach A z m
    · -- The ball is closed under open edges.
      refine .inl (hcl.antisymm fun y hy ↦ ?_)
      have := G.eq_of_compatible A (σ := fun y ↦ y ∈ G.reach A z m) (fun e he ↦ propext ⟨?_, ?_⟩)
        (mem_cluster.mp hy)
      · exact hsub (this.mp (reach_mono (Nat.zero_le m) (mem_singleton_self z)))
      · exact fun hs ↦ heq ▸ mem_reach_succ.mpr (.inr ⟨e, he, .inl ⟨hs, rfl⟩⟩)
      · exact fun hd ↦ heq ▸ mem_reach_succ.mpr (.inr ⟨e, he, .inr ⟨hd, rfl⟩⟩)
    · have := card_lt_card (hsub.ssubset_of_ne (Ne.symm heq))
      exact .inr (by omega)

/-! ## The order of the tiles -/

variable {ι : Type*} (G) (H : ι → Finset V)

/-- The cluster of `z` meets the tile `H i`. -/
def Met (A : Finset E) (z : V) (i : ι) : Prop := ∃ x ∈ H i, G.Linked A z x

/-- The distance from `z` to the tile `H i`. It is `0` for a tile that is not met. -/
def time (A : Finset E) (z : V) (i : ι) : ℕ := sInf {m | ∃ x ∈ H i, x ∈ G.reach A z m}

/-- The tile `H i` is met and comes before the tile `H j`. Ties are broken by the order of the
indices. -/
def Before [LinearOrder ι] (A : Finset E) (z : V) (i j : ι) : Prop :=
  G.Met H A z i ∧ (G.time H A z i < G.time H A z j ∨ G.time H A z i = G.time H A z j ∧ i < j)

variable {G H}

theorem Met.mem_time {i : ι} (h : G.Met H A z i) : ∃ x ∈ H i, x ∈ G.reach A z (G.time H A z i) := by
  obtain ⟨x, hx, hl⟩ := h
  obtain ⟨m, hm⟩ := exists_mem_reach hl
  exact Nat.sInf_mem (s := {m | ∃ x ∈ H i, x ∈ G.reach A z m}) ⟨m, x, hx, hm⟩

theorem notMem_of_lt_time {i : ι} {m : ℕ} (hm : m < G.time H A z i) :
    ∀ x ∈ H i, x ∉ G.reach A z m := fun x hx h ↦
  Nat.notMem_of_lt_sInf hm ⟨x, hx, h⟩

theorem time_le {i : ι} {m : ℕ} {x : V} (hx : x ∈ H i) (h : x ∈ G.reach A z m) :
    G.time H A z i ≤ m := Nat.sInf_le ⟨x, hx, h⟩

/-- The distance to a tile does not depend on the edges inside. -/
theorem Met.congr {j : ι} (h : ∀ e, ¬ (G.src e ∈ H j ∧ G.dst e ∈ H j) → (e ∈ A ↔ e ∈ B))
    (hj : G.Met H A z j) : G.Met H B z j ∧ G.time H B z j = G.time H A z j ∧
      ∀ m ≤ G.time H A z j, G.reach A z m = G.reach B z m := by
  have heq := reach_congr (z := z) h fun m hm ↦ notMem_of_lt_time hm
  obtain ⟨x, hx, hxA⟩ := hj.mem_time
  have hxB : x ∈ G.reach B z (G.time H A z j) := heq _ le_rfl ▸ hxA
  have hB : G.Met H B z j := ⟨x, hx, linked_of_mem_reach hxB⟩
  refine ⟨hB, (time_le hx hxB).antisymm (not_lt.mp fun hlt ↦ ?_), heq⟩
  obtain ⟨y, hy, hyB⟩ := hB.mem_time
  exact notMem_of_lt_time hlt y hy (heq _ hlt.le ▸ hyB)

variable [LinearOrder ι]

theorem Before.congr {i j : ι} (h : ∀ e, ¬ (G.src e ∈ H j ∧ G.dst e ∈ H j) → (e ∈ A ↔ e ∈ B))
    (hj : G.Met H A z j) (hi : G.Before H A z i j) : G.Before H B z i j := by
  obtain ⟨-, ht, heq⟩ := hj.congr h
  obtain ⟨x, hx, hxA⟩ := hi.1.mem_time
  have hle : G.time H A z i ≤ G.time H A z j := hi.2.elim le_of_lt fun h ↦ h.1.le
  have hxB : x ∈ G.reach B z (G.time H A z i) := heq _ hle ▸ hxA
  have hiB := time_le hx hxB
  refine ⟨⟨x, hx, linked_of_mem_reach hxB⟩, ?_⟩
  rw [ht]
  rcases hi.2 with hlt | ⟨he, hlt⟩
  · exact .inl (hiB.trans_lt hlt)
  · exact (lt_or_eq_of_le (hiB.trans he.le)).imp id fun h ↦ ⟨h, hlt⟩

theorem not_before_self (i : ι) : ¬ G.Before H A z i i := fun h ↦
  h.2.elim (lt_irrefl _) fun h ↦ lt_irrefl _ h.2

theorem Before.trans {i j k : ι} (h : G.Before H A z i j) (h' : G.Before H A z j k) :
    G.Before H A z i k := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h₁ | ⟨h₁, h₂⟩ <;> rcases h'.2 with h₃ | ⟨h₃, h₄⟩
  · exact .inl (h₁.trans h₃)
  · exact .inl (h₃ ▸ h₁)
  · exact .inl (h₁ ▸ h₃)
  · exact .inr ⟨h₁.trans h₃, h₂.trans h₄⟩

theorem before_or {i j : ι} (hi : G.Met H A z i) (hj : G.Met H A z j) (hij : i ≠ j) :
    G.Before H A z i j ∨ G.Before H A z j i := by
  rcases lt_trichotomy (G.time H A z i) (G.time H A z j) with h | h | h
  · exact .inl ⟨hi, .inl h⟩
  · exact hij.lt_or_gt.imp (fun h' ↦ ⟨hi, .inr ⟨h, h'⟩⟩) fun h' ↦ ⟨hj, .inr ⟨h.symm, h'⟩⟩
  · exact .inr ⟨hj, .inl h⟩

theorem not_before_of_before {i j : ι} (h : G.Before H A z i j) : ¬ G.Before H A z j i :=
  fun h' ↦ not_before_self i (h.trans h')

variable [Fintype ι]

variable (G H) in
/-- The number of tiles before the tile `H j`. -/
def rank (A : Finset E) (z : V) (j : ι) : ℕ := #{i | G.Before H A z i j}

variable (G H) in
/-- The first `k` tiles that are met. -/
def first (A : Finset E) (z : V) (k : ℕ) : Finset ι := {j | G.Met H A z j ∧ G.rank H A z j < k}

theorem mem_first {k : ℕ} {j : ι} : j ∈ G.first H A z k ↔ G.Met H A z j ∧ G.rank H A z j < k := by
  simp [first]

theorem Before.rank_lt {i j : ι} (h : G.Before H A z i j) : G.rank H A z i < G.rank H A z j := by
  refine card_lt_card (ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr ⟨i, ?_, ?_⟩)
  · exact mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.trans h⟩
  · exact mem_filter.mpr ⟨mem_univ i, h⟩
  · exact fun hi ↦ not_before_self i (mem_filter.mp hi).2

theorem card_first_le (k : ℕ) : #(G.first H A z k) ≤ k := by
  have := card_le_card_of_injOn (s := G.first H A z k) (t := range k) (G.rank H A z)
    (fun j hj ↦ mem_coe.mpr (mem_range.mpr (mem_first.mp (mem_coe.mp hj)).2)) fun i hi j hj hij ↦ ?_
  · rwa [card_range] at this
  · by_contra hne
    rcases before_or (mem_first.mp (mem_coe.mp hi)).1 (mem_first.mp (mem_coe.mp hj)).1 hne with
      h | h
    · exact h.rank_lt.ne hij
    · exact h.rank_lt.ne' hij

theorem first_eq {k : ℕ} (h : #{i | G.Met H A z i} ≤ k) :
    G.first H A z k = ({i | G.Met H A z i} : Finset ι) := by
  ext j
  rw [mem_first, mem_filter]
  refine ⟨fun hj ↦ ⟨mem_univ j, hj.1⟩, fun ⟨_, hj⟩ ↦ ⟨hj, lt_of_lt_of_le ?_ h⟩⟩
  refine card_lt_card (ssubset_iff_of_subset (fun i hi ↦ ?_) |>.mpr ⟨j, ?_, ?_⟩)
  · exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.1⟩
  · exact mem_filter.mpr ⟨mem_univ j, hj⟩
  · exact fun hj ↦ not_before_self j (mem_filter.mp hj).2

/-! ## The second moment -/

omit [LinearOrder ι] [Fintype ι] in
/-- The square of a sum, with the terms of each product in a given order. -/
theorem sq_sum_eq {F : Finset ι} {r : ι → ι → Prop} (f : ι → ℝ) (h₀ : ∀ i, ¬ r i i)
    (h₁ : ∀ i j, r i j → ¬ r j i) (h₂ : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → r i j ∨ r j i) :
    (∑ i ∈ F, f i) ^ 2 =
      ∑ i ∈ F, f i ^ 2 + 2 * ∑ j ∈ F, f j * ∑ i ∈ F with r i j, f i := by
  have e₁ : ∑ j ∈ F, f j * ∑ i ∈ F with r i j, f i =
      ∑ j ∈ F, ∑ i ∈ F, if r i j then f j * f i else 0 :=
    sum_congr rfl fun j _ ↦ by rw [mul_sum, sum_filter]
  have e₂ : ∑ j ∈ F, f j * ∑ i ∈ F with r i j, f i =
      ∑ j ∈ F, ∑ i ∈ F, if r j i then f j * f i else 0 := by
    rw [e₁, sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have e₃ : ∑ i ∈ F, f i ^ 2 = ∑ j ∈ F, ∑ i ∈ F, if j = i then f j * f i else 0 :=
    sum_congr rfl fun j hj ↦ by rw [sum_ite_eq, ite_eq_left hj, sq]
  rw [two_mul]
  nth_rewrite 1 [e₁]
  rw [e₂, e₃, sq, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hij : j = i
  · subst hij
    simp [h₀ j]
  · rcases h₂ i hi j hj (Ne.symm hij) with h | h
    · simp [hij, h, h₁ _ _ h]
    · simp [hij, h, h₁ _ _ h]

variable [Fintype E] {T : ι → Finset E} {v : E → ℝ} {q : ℝ}

/-- The sum of the excesses of the first `k` tiles has second moment at most `k`. -/
theorem expect_sq_first_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    (hH : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hT : ∀ i, ∀ e ∈ T i, G.src e ∈ H i ∧ G.dst e ∈ H i) (z : V) (k : ℕ) :
    (G.fk v hv q (zero_lt_one.trans_le hq)).expect
      (fun A ↦ (∑ i ∈ G.first H A z k, G.excess v q (T i) A) ^ 2) ≤ k := by
  have hq₀ := zero_lt_one.trans_le hq
  have hdis : ∀ {i j}, i ≠ j → Disjoint (T i) (T j) := fun {i j} hij ↦
    Finset.disjoint_left.mpr fun e he he' ↦
      Finset.disjoint_left.mp (hH hij) (hT i e he).1 (hT j e he').1
  let g : ι → Finset E → ℝ := fun j A ↦ if G.Met H A z j ∧ G.rank H A z j < k then
    ∑ i with G.Before H A z i j, G.excess v q (T i) A else 0
  -- The square is at most the number of terms plus the products of different terms.
  have hpt : ∀ A, (∑ i ∈ G.first H A z k, G.excess v q (T i) A) ^ 2 ≤
      k + (2 : ℝ) • ∑ j, G.excess v q (T j) A * g j A := by
    intro A
    rw [sq_sum_eq (r := G.Before H A z) _ not_before_self (fun i j ↦ not_before_of_before)
      fun i hi j hj ↦ before_or (mem_first.mp hi).1 (mem_first.mp hj).1, smul_eq_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le_two)
    · calc ∑ i ∈ G.first H A z k, G.excess v q (T i) A ^ 2
          ≤ ∑ i ∈ G.first H A z k, (1 : ℝ) := sum_le_sum fun i _ ↦ G.excess_sq_le hv hq₀ _ _
        _ = #(G.first H A z k) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ k := Nat.cast_le.mpr (card_first_le k)
    · rw [first, sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : G.Met H A z j ∧ G.rank H A z j < k
      · rw [ite_eq_left hj, show g j A = _ from ite_eq_left hj]
        congr 1
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨⟨h.1, h.rank_lt.trans hj.2⟩, h⟩⟩
      · rw [ite_eq_right hj, show g j A = _ from ite_eq_right hj, mul_zero]
  -- Opening the later tile of a pair does not change the order.
  have hneg : ∀ j, (G.fk v hv q hq₀).expect (fun A ↦ G.excess v q (T j) A * g j A) ≤ 0 := by
    intro j
    rw [G.expect_excess hv hq₀, ← Weight.expect_const (G.fk v hv q hq₀) (0 : ℝ)]
    refine Weight.expect_mono _ fun A ↦ mul_nonpos_of_nonneg_of_nonpos
      (G.tileProb_nonneg hv hq₀ _ _) (sub_nonpos.mpr ?_)
    have hAB : ∀ e, ¬ (G.src e ∈ H j ∧ G.dst e ∈ H j) → (e ∈ A ↔ e ∈ A ∪ T j) := fun e he ↦
      ⟨fun h ↦ mem_union_left _ h, fun h ↦ (mem_union.mp h).resolve_right fun h' ↦ he (hT j e h')⟩
    have hBA := fun e he ↦ (hAB e he).symm
    by_cases hj : G.Met H A z j
    · have hj' := (hj.congr hAB).1
      have hb : ∀ i, G.Before H A z i j ↔ G.Before H (A ∪ T j) z i j := fun i ↦
        ⟨fun h ↦ h.congr hAB hj, fun h ↦ h.congr hBA hj'⟩
      have hr : G.rank H A z j = G.rank H (A ∪ T j) z j := by simp only [rank, hb]
      by_cases hk : G.rank H A z j < k
      · rw [show g j A = _ from ite_eq_left ⟨hj, hk⟩,
          show g j (A ∪ T j) = _ from ite_eq_left ⟨hj', hr ▸ hk⟩]
        simp only [hb]
        refine sum_le_sum fun i hi ↦ G.excess_mono hv hq (hdis fun hij ↦ ?_)
        exact not_before_self j (hij ▸ (mem_filter.mp hi).2)
      · rw [show g j A = _ from ite_eq_right fun h ↦ hk h.2,
          show g j (A ∪ T j) = _ from ite_eq_right fun h ↦ hk (hr ▸ h.2)]
    · rw [show g j A = _ from ite_eq_right fun h ↦ hj h.1,
        show g j (A ∪ T j) = _ from ite_eq_right fun h ↦ hj (h.1.congr hBA).1]
  refine (Weight.expect_mono _ hpt).trans ?_
  have hs : (G.fk v hv q hq₀).expect (fun A ↦ ∑ j, G.excess v q (T j) A * g j A) =
      ∑ j, (G.fk v hv q hq₀).expect fun A ↦ G.excess v q (T j) A * g j A := by
    unfold Weight.expect
    simp only [smul_eq_mul, mul_sum]
    exact sum_comm
  rw [Weight.expect_add, Weight.expect_const, Weight.expect_smul, hs, smul_eq_mul]
  have := sum_nonpos fun j (_ : j ∈ univ) ↦ hneg j
  linarith

end StatMech.Network
