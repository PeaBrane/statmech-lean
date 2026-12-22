module

public import StatMech.Percolation.SiteBond.Model
public import Mathlib.Data.Int.Interval

/-!
# Overlapping blocks

Deterministic part of the renormalization. The block `block x K` is `[x, x + 2K)`. It is good at
level `t` if some component of the graph induced on it has at least `t` points. For
`t > 3K / 2` the large components of overlapping good blocks `block x K` and `block (x + K) K` meet.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.SiteBond

/-- The block `[x, x + 2K)`. -/
def block (x : ℤ) (K : ℕ) : Finset ℤ := Ico x (x + 2 * K)

theorem mem_block {x y : ℤ} {K : ℕ} : y ∈ block x K ↔ x ≤ y ∧ y < x + 2 * K := by
  simp [block]

theorem card_block (x : ℤ) (K : ℕ) : (block x K).card = 2 * K := by
  simp [block]; omega

/-- Connection inside a finite set of sites. -/
def Conn (η : Sym2 ℤ → Bool) (B : Finset ℤ) : ℤ → ℤ → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ B ∧ y ∈ B ∧ Link η x y

theorem link_symm {η : Sym2 ℤ → Bool} {x y : ℤ} (h : Link η x y) : Link η y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩

variable {η η' : Sym2 ℤ → Bool} {B B' : Finset ℤ} {x y z : ℤ} {t t' : ℝ}

theorem Conn.symm (h : Conn η B x y) : Conn η B y x := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head ⟨hab.2.1, hab.1, link_symm hab.2.2⟩ ih

theorem Conn.trans (h : Conn η B x y) (h' : Conn η B y z) : Conn η B x z :=
  Relation.ReflTransGen.trans h h'

theorem Conn.mono (hB : B ⊆ B') (h : Conn η B x y) : Conn η B' x y :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨hB h.1, hB h.2.1, h.2.2⟩) _ _ h

theorem Conn.link (h : Conn η B x y) : Relation.ReflTransGen (Link η) x y :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ h.2.2) _ _ h

/-- The component of `v` in the graph induced on `B`. -/
def comp (η : Sym2 ℤ → Bool) (B : Finset ℤ) (v : ℤ) : Finset ℤ := B.filter (Conn η B v)

/-- The points of `B` whose component in `B` has at least `t` points. -/
def big (η : Sym2 ℤ → Bool) (B : Finset ℤ) (t : ℝ) : Finset ℤ :=
  B.filter fun v ↦ t ≤ (comp η B v).card

/-- Some component of the graph induced on `B` has at least `t` points. -/
def Good (η : Sym2 ℤ → Bool) (B : Finset ℤ) (t : ℝ) : Prop := (big η B t).Nonempty

theorem big_subset : big η B t ⊆ B := filter_subset _ _

/-- The large components depend only on the sites of `B` and the pairs inside `B`. -/
theorem big_congr (h : ∀ e ∈ B.sym2, η' e = η e) (t : ℝ) : big η' B t = big η B t := by
  have hc : Conn η' B = Conn η B := by
    unfold Conn
    congr 1
    funext x y
    refine propext (and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_)
    rw [Link, Link, h _ (mk_mem_sym2_iff.mpr ⟨hx, hx⟩), h _ (mk_mem_sym2_iff.mpr ⟨hy, hy⟩),
      h _ (mk_mem_sym2_iff.mpr ⟨hx, hy⟩)]
  unfold big comp
  rw [hc]

/-- A set of mutually connected points lies in `big` once it is large enough. -/
theorem mem_big_of_connected {A : Finset ℤ} (hA : A ⊆ B) (ht : t ≤ A.card) {v : ℤ} (hv : v ∈ A)
    (hc : ∀ u ∈ A, Conn η B v u) : v ∈ big η B t := by
  refine mem_filter.mpr ⟨hA hv, ht.trans ?_⟩
  exact_mod_cast card_le_card fun u hu ↦ mem_filter.mpr ⟨hA hu, hc u hu⟩

theorem Good.le_card (h : Good η B t) : t ≤ (big η B t).card := by
  obtain ⟨v, hv⟩ := h
  have hv' := mem_filter.mp hv
  refine hv'.2.trans ?_
  refine Nat.cast_le.mpr (card_le_card fun u hu ↦ ?_)
  have hu' := mem_filter.mp hu
  refine mem_filter.mpr ⟨hu'.1, hv'.2.trans ?_⟩
  refine Nat.cast_le.mpr (card_le_card fun w hw ↦ ?_)
  have hw' := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw'.1, hu'.2.symm.trans hw'.2⟩

/-- There is at most one component with more than half of the points. -/
theorem conn_of_mem_big (h : (B.card : ℝ) < 2 * t) (hx : x ∈ big η B t) (hy : y ∈ big η B t) :
    Conn η B x y := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hn : ¬ Disjoint (comp η B x) (comp η B y) := by
    intro hd
    have h1 := card_union_of_disjoint hd
    have h2 : (comp η B x ∪ comp η B y).card ≤ B.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h3 : ((comp η B x).card : ℝ) + (comp η B y).card ≤ B.card := by
      rw [h1] at h2; exact_mod_cast h2
    linarith
  obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.mp hn
  exact (mem_filter.mp hu).2.trans (mem_filter.mp hu').2.symm

/-- Points of components with at least two points are present sites. -/
theorem present_of_mem_big (h : 1 < t) (hx : x ∈ big η B t) : η s(x, x) = true := by
  have h1 : 1 < (comp η B x).card := by
    exact_mod_cast h.trans_le (mem_filter.mp hx).2
  obtain ⟨u, hu, hne⟩ := exists_mem_ne h1 x
  rcases Relation.ReflTransGen.cases_head (mem_filter.mp hu).2 with rfl | ⟨z, hz, -⟩
  · exact absurd rfl hne
  · exact hz.2.2.2.1

/-! ### Runs of good blocks -/

/-- The sub-block `[x + jK, x + (j + 2)K)`. -/
abbrev sub (x : ℤ) (K j : ℕ) : Finset ℤ := block (x + j * K) K

theorem sub_subset {C K j : ℕ} (h : j + 2 ≤ 2 * C) : sub x K j ⊆ block x (C * K) := by
  intro y hy
  rw [mem_block] at hy ⊢
  have h1 : ((j : ℤ) + 2) * K ≤ 2 * C * K := by
    exact_mod_cast Nat.mul_le_mul_right K h
  have h2 : (0 : ℤ) ≤ j * K := by positivity
  push_cast
  constructor <;> nlinarith

/-- The large components of two overlapping good blocks meet. -/
theorem big_meet {K j : ℕ} (ht : 3 * (K : ℝ) < 2 * t) (h : Good η (sub x K j) t)
    (h' : Good η (sub x K (j + 1)) t) :
    ∃ u, u ∈ big η (sub x K j) t ∧ u ∈ big η (sub x K (j + 1)) t := by
  by_contra hn
  push Not at hn
  have h1 := card_union_of_disjoint (disjoint_left.mpr hn)
  have h2 : big η (sub x K j) t ∪ big η (sub x K (j + 1)) t ⊆
      Ico (x + j * K) (x + j * K + 3 * K) := by
    intro u hu
    rw [mem_Ico]
    rcases mem_union.mp hu with hu | hu <;> have := mem_block.mp (big_subset hu) <;>
      push_cast at this <;> constructor <;> nlinarith
  have h3 := card_le_card h2
  rw [h1, Int.card_Ico] at h3
  have h4 : (big η (sub x K j) t).card + (big η (sub x K (j + 1)) t).card ≤ 3 * K := by omega
  have h5 : ((big η (sub x K j) t).card : ℝ) + (big η (sub x K (j + 1)) t).card ≤ 3 * K := by
    exact_mod_cast h4
  linarith [h.le_card, h'.le_card]

/-- The large components of a run of good blocks lie in one component. -/
theorem conn_run {K i j : ℕ} (hij : i ≤ j) (ht : 3 * (K : ℝ) < 2 * t)
    (hg : ∀ k, i ≤ k → k ≤ j → Good η (sub x K k) t) (hB : ∀ k, i ≤ k → k ≤ j → sub x K k ⊆ B)
    (hy : y ∈ big η (sub x K i) t) (hz : z ∈ big η (sub x K j) t) : Conn η B y z := by
  have hc (k : ℕ) : ((sub x K k).card : ℝ) < 2 * t := by
    rw [card_block]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  induction j, hij using Nat.le_induction generalizing z with
  | base => exact (conn_of_mem_big (hc i) hy hz).mono (hB i le_rfl le_rfl)
  | succ j hij ih =>
    obtain ⟨u, hu, hu'⟩ := big_meet ht (hg j hij (by omega)) (hg (j + 1) (by omega) le_rfl)
    exact (ih (fun k h1 h2 ↦ hg k h1 (by omega)) (fun k h1 h2 ↦ hB k h1 (by omega)) hu).trans
      ((conn_of_mem_big (hc _) hu' hz).mono (hB _ (by omega) le_rfl))

/-- The union of the large components of the blocks `f 0, …, f (n - 1)`. -/
def bigs (η : Sym2 ℤ → Bool) (x : ℤ) (K : ℕ) (t : ℝ) (f : ℕ → ℕ) (n : ℕ) : Finset ℤ :=
  (range n).biUnion fun k ↦ big η (sub x K (f k)) t

theorem mem_bigs {K n : ℕ} {f : ℕ → ℕ} :
    y ∈ bigs η x K t f n ↔ ∃ k < n, y ∈ big η (sub x K (f k)) t := by
  simp [bigs]

theorem disjoint_sub {K i j : ℕ} (h : i + 2 ≤ j) : Disjoint (sub x K i) (sub x K j) := by
  rw [disjoint_left]
  intro u hu hu'
  rw [mem_block] at hu hu'
  have : ((i : ℤ) + 2) * K ≤ j * K := by exact_mod_cast Nat.mul_le_mul_right K h
  nlinarith

theorem pairwise_disjoint_big {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < n, ∀ l < n, k ≠ l → f k + 2 ≤ f l ∨ f l + 2 ≤ f k) :
    ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k ↦ big η (sub x K (f k)) t := by
  intro k hk l hl hkl
  rcases hf k (by simpa using hk) l (by simpa using hl) hkl with h | h
  · exact (disjoint_sub h).mono big_subset big_subset
  · exact (disjoint_sub h).symm.mono big_subset big_subset

/-- Separated good blocks contribute `t` points each. -/
theorem le_card_bigs {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < n, ∀ l < n, k ≠ l → f k + 2 ≤ f l ∨ f l + 2 ≤ f k)
    (hg : ∀ k < n, Good η (sub x K (f k)) t) : n * t ≤ (bigs η x K t f n).card := by
  rw [bigs, card_biUnion (pairwise_disjoint_big hf)]
  push_cast
  calc (n : ℝ) * t = ∑ _k ∈ range n, t := by simp
    _ ≤ _ := sum_le_sum fun k hk ↦ (hg k (mem_range.mp hk)).le_card

end StatMech.SiteBond
