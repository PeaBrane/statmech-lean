module

public import StatMech.Percolation.Excess.Response
public import StatMech.RandomCurrent.Exploration

/-!
# Edges between large clusters of a finite network

Let `I` be a set of edges of a finite network that are open with the same probability `p`. An edge
of `I` that joins two different clusters is closed, although it had a chance `p` to be open. So the
number of such edges between large clusters is small on average. The bound follows from an identity
for the sum over the clusters `C` of `(1 - exp (-h |C|)) D(C)`, where `D(C)` is the number of open
edges of `I` that touch `C` minus its expected value, and from an exponential moment of `D(C)`. The
latter comes from an exploration of `C`.

* `sum_separate_le`: the bound for the mean number of these edges.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Separate

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-! ### Finite means -/

/-- The mean over independent bits as an expectation for a product weight. -/
theorem bitMean_eq_expect (u : E → ℝ≥0) (g : (E → Bool) → ℝ) :
    bitMean (fun e ↦ u e) g =
      (Weight.product fun e ↦ Weight.bernoulli (openProb (u e))).expect g := by
  rw [Weight.expect_prob]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [Weight.product_prob]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  cases h : ω e <;> simp [Weight.prob, Weight.total, Weight.bernoulli, openProb, Bond.activation]

/-- Averaging over one bit first. -/
theorem bitMean_split (u : E → ℝ≥0) (e : E) (g : (E → Bool) → ℝ) :
    bitMean (fun e ↦ u e) g = bitMean (fun e ↦ u e) fun ω ↦
      (openProb (u e) : ℝ) * g (Function.update ω e true) +
        (1 - (openProb (u e) : ℝ)) * g (Function.update ω e false) := by
  rw [bitMean_eq_expect, bitMean_eq_expect,
    ← Weight.resample _ _ e (fun _ _ ↦ rfl) g]
  simp only [Weight.bernoulli_expect]

/-! ### The change of the clusters by one edge -/

/-- The edge `e` has an end in the cluster of `x`. -/
def Touch (A : Finset E) (x : V) (e : E) : Prop := G.Linked A x (G.src e) ∨ G.Linked A x (G.dst e)

/-- The share of the vertex `x` in the term `1 - exp (-h |C|)` of its cluster. -/
def share (h : ℝ) (A : Finset E) (x : V) : ℝ := hit h (size G A x) / size G A x

/-- The terms of the clusters that `e` touches. -/
def ends (h : ℝ) (A : Finset E) (e : E) : ℝ := ∑ x with Touch G A x e, share G h A x

theorem hit_add (h : ℝ) (m n : ℕ) : hit h (m + n) = hit h m + hit h n - hit h m * hit h n := by
  unfold hit
  push_cast
  rw [mul_add, neg_add, Real.exp_add]
  ring

omit [Fintype E] in
theorem ends_of_linked (h : ℝ) {A : Finset E} {e : E} (he : G.Linked A (G.src e) (G.dst e)) :
    ends G h A e = hit h (size G A (G.src e)) := by
  rw [← sum_cluster G A (hit h) (G.src e)]
  refine sum_congr (filter_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Touch, Network.Linked] at he ⊢
  rw [← he, or_self, eq_comm]

omit [Fintype E] in
theorem ends_of_not_linked (h : ℝ) {A : Finset E} {e : E}
    (he : ¬G.Linked A (G.src e) (G.dst e)) :
    ends G h A e = hit h (size G A (G.src e)) + hit h (size G A (G.dst e)) := by
  rw [← sum_cluster G A (hit h) (G.src e), ← sum_cluster G A (hit h) (G.dst e), ← sum_union]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    rw [← filter_or]
    refine filter_congr fun x _ ↦ ?_
    simp only [Touch, Network.Linked]
    rw [eq_comm, @eq_comm _ (G.block A x)]
  · refine disjoint_filter.mpr fun x _ h₁ h₂ ↦ he ?_
    simp only [Network.Linked] at h₁ h₂ ⊢
    rw [h₁, h₂]

omit [Fintype E] in
theorem size_insert_src {A : Finset E} {e : E} (he : ¬G.Linked A (G.src e) (G.dst e)) :
    size G (insert e A) (G.src e) = size G A (G.src e) + size G A (G.dst e) := by
  unfold size
  rw [← card_union_of_disjoint]
  · rw [← filter_or]
    congr 1
    refine filter_congr fun x _ ↦ ?_
    rw [G.linked_insert]
    simp only [Network.Linked] at he ⊢
    tauto
  · refine disjoint_filter.mpr fun x _ h₁ h₂ ↦ he ?_
    simp only [Network.Linked] at h₁ h₂ ⊢
    rw [h₁, h₂]

/-- The number `1` for an open edge and `0` for a closed one, minus the probability `p`. -/
def dev (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

/-- The product of the two terms at the ends of an edge between different clusters. -/
def gap (h : ℝ) (A : Finset E) (e : E) : ℝ :=
  if G.Linked A (G.src e) (G.dst e) then 0
  else hit h (size G A (G.src e)) * hit h (size G A (G.dst e))

/-- The identity for one edge. -/
theorem mean_dev_mul_ends (h : ℝ) (u : E → ℝ≥0) (e : E) :
    bitMean (fun e ↦ u e) (fun ω ↦ dev (openProb (u e)) (ω e) * ends G h (openBonds ω) e) =
      -(openProb (u e) * bitMean (fun e ↦ u e) fun ω ↦ gap G h (openBonds ω) e) := by
  rw [bitMean_split u e, bitMean_split u e fun ω ↦ gap G h (openBonds ω) e, ← bitMean_const_mul,
    ← neg_one_mul, ← bitMean_const_mul]
  congr 1
  funext ω
  set A := openBonds (Function.update ω e false) with hA
  have ht : openBonds (Function.update ω e true) = insert e A := by
    rw [hA, ← openBonds_update, Function.update_idem]
  have hl : G.Linked (insert e A) (G.src e) (G.dst e) := G.edge_linked _ (mem_insert_self e A)
  rw [ht, ends_of_linked G h hl, gap, ite_eq_left hl]
  simp only [Function.update_self, dev, ite_true, Bool.false_eq_true, ite_false]
  by_cases he : G.Linked A (G.src e) (G.dst e)
  · rw [size_insert_of_linked G A e he, ends_of_linked G h he, gap, ite_eq_left he]
    ring
  · rw [size_insert_src G he, hit_add, ends_of_not_linked G h he, gap, ite_eq_right he]
    ring

/-! ### Exploration of a cluster -/

/-- The edges of `I` that touch the cluster of `x`. -/
def touched (I : Finset E) (x : V) (ω : E → Bool) : Finset E :=
  I.filter fun e ↦ Touch G (openBonds ω) x e

/-- The number of open edges among the touched ones, minus `p` for each. -/
def excessOpen (p : ℝ) (I : Finset E) (x : V) (ω : E → Bool) : ℝ :=
  ∑ e ∈ touched G I x ω, dev p (ω e)

omit [Fintype V] in
/-- The cluster of `x` is determined by the bits of the edges that touch it. -/
theorem linked_iff_of_agree {b b' : E → Bool} {x : V}
    (h : ∀ e, Touch G (openBonds b) x e → b' e = b e) (y : V) :
    G.Linked (openBonds b') x y ↔ G.Linked (openBonds b) x y := by
  have mem {b : E → Bool} {e : E} : e ∈ openBonds b ↔ b e = true := by simp [openBonds]
  have h₁ (y : V) (hy : G.Linked (openBonds b') x y) : G.Linked (openBonds b) x y := by
    have hc : G.Compatible (openBonds b') fun y ↦ G.Linked (openBonds b) x y := fun e he ↦ by
      have hopen (ht : Touch G (openBonds b) x e) :
          G.Linked (openBonds b) (G.src e) (G.dst e) :=
        G.edge_linked _ (mem.mpr ((h e ht).symm.trans (mem.mp he)))
      exact propext ⟨fun hs ↦ hs.trans (hopen (.inl hs)),
        fun hd ↦ hd.trans (hopen (.inr hd)).symm⟩
    exact (G.eq_of_compatible _ hc hy).mp rfl
  refine ⟨h₁ y, fun hy ↦ ?_⟩
  have hc : G.Compatible (openBonds b) fun y ↦ G.Linked (openBonds b') x y := fun e he ↦ by
    have hopen (ht : Touch G (openBonds b) x e) :
        G.Linked (openBonds b') (G.src e) (G.dst e) :=
      G.edge_linked _ (mem.mpr ((h e ht).trans (mem.mp he)))
    exact propext ⟨fun hs ↦ hs.trans (hopen (.inl (h₁ _ hs))),
      fun hd ↦ hd.trans (hopen (.inr (h₁ _ hd))).symm⟩
  exact (G.eq_of_compatible _ hc hy).mp rfl

omit [Fintype V] in
theorem touched_eq_of_agree {I : Finset E} {b b' : E → Bool} {x : V}
    (h : ∀ e, e ∉ I ∨ e ∈ touched G I x b → b' e = b e) :
    touched G I x b' = touched G I x b := by
  have hl := linked_iff_of_agree G (x := x) (b := b) (b' := b') fun e he ↦ by
    by_cases hI : e ∈ I
    exacts [h e (.inr (mem_filter.mpr ⟨hI, he⟩)), h e (.inl hI)]
  exact filter_congr fun e _ ↦ or_congr (hl _) (hl _)

/-- The exponential moment of one centered bit. -/
theorem exp_dev_le {p s : ℝ} (hp : 0 ≤ p) (hs : |s| ≤ 1) :
    p * Real.exp (s * dev p true) + (1 - p) * Real.exp (s * dev p false) ≤
      Real.exp (p * s ^ 2) := by
  have h₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
  calc _ = Real.exp (-(s * p)) * (p * (Real.exp s - 1) + 1) := by
        simp only [dev, ite_true, Bool.false_eq_true, ite_false]
        rw [show s * (1 - p) = -(s * p) + s by ring, show s * (0 - p) = -(s * p) by ring,
          Real.exp_add]
        ring
    _ ≤ Real.exp (-(s * p)) * Real.exp (p * (Real.exp s - 1)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp (p * (Real.exp s - 1 - s)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hp)

variable {I : Finset E} {u : E → ℝ≥0} {κ : ℝ≥0}

omit [Fintype V] in
/-- The exponential moment of the touched edges, by exploration. -/
theorem mean_exp_le (hI : ∀ e ∈ I, u e = κ) {s : ℝ} (hs : |s| ≤ 1) (x : V) :
    bitMean (fun e ↦ u e) (fun ω ↦ Real.exp (s * excessOpen G (openProb κ) I x ω -
      openProb κ * s ^ 2 * #(touched G I x ω))) ≤ 1 := by
  set p := (openProb κ : ℝ) with hp
  have hp₀ : 0 ≤ p := (openProb κ).2.1
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr (openProb κ).2.2
  set Z := p * Real.exp (s * dev p true) + (1 - p) * Real.exp (s * dev p false) with hZ
  have hZ₀ : 0 < Z := by
    rcases hp₀.eq_or_lt with h | h
    · rw [hZ, ← h]; simp [Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (Real.exp_pos _))
        (mul_nonneg hp₁ (Real.exp_pos _).le)
  have key := RandomCurrent.GGR.stopped_prod I
    (fun e ↦ Weight.bernoulli (openProb (u e))) (fun _ b ↦ Real.exp (s * dev p b) / Z)
    (fun e he ↦ by
      rw [hI e he, Weight.bernoulli_expect, ← hp, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_self hZ₀.ne')
    (touched G I x) (fun b ↦ filter_subset _ _) fun b b' h ↦ touched_eq_of_agree G h
  rw [bitMean_eq_expect, ← key]
  refine Weight.expect_mono _ fun ω ↦ ?_
  rw [excessOpen, mul_sum, mul_comm _ (#(touched G I x ω) : ℝ), ← nsmul_eq_mul, ← sum_const,
    ← sum_sub_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun e _ ↦ (Real.exp_pos _).le) fun e _ ↦ ?_
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hZ₀ (exp_dev_le hp₀ hs)

/-! ### The bound -/

theorem card_touched_le (hsrc : Set.InjOn G.src I) (hdst : Set.InjOn G.dst I) (x : V)
    (ω : E → Bool) : #(touched G I x ω) ≤ 2 * size G (openBonds ω) x := by
  have h₁ : #(I.filter fun e ↦ G.Linked (openBonds ω) x (G.src e)) ≤ size G (openBonds ω) x :=
    card_le_card_of_injOn G.src (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)
      fun e he e' he' ↦ hsrc (mem_filter.mp he).1 (mem_filter.mp he').1
  have h₂ : #(I.filter fun e ↦ G.Linked (openBonds ω) x (G.dst e)) ≤ size G (openBonds ω) x :=
    card_le_card_of_injOn G.dst (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)
      fun e he e' he' ↦ hdst (mem_filter.mp he).1 (mem_filter.mp he').1
  have h₃ : touched G I x ω = (I.filter fun e ↦ G.Linked (openBonds ω) x (G.src e)) ∪
      I.filter fun e ↦ G.Linked (openBonds ω) x (G.dst e) := by
    ext e
    rw [touched, mem_union, mem_filter, mem_filter, mem_filter, ← and_or_left]
    rfl
  rw [h₃]
  exact (card_union_le _ _).trans (by omega)

omit [Fintype E] in
theorem share_nonneg {h : ℝ} (hh : 0 ≤ h) (A : Finset E) (x : V) : 0 ≤ share G h A x :=
  div_nonneg (hit_mem_Icc hh _).1 (Nat.cast_nonneg _)

/-- The mean of `|D(C)| (1 - exp (-h |C|)) / |C|` for the cluster `C` of `x`. -/
theorem mean_abs_mul_share_le (hI : ∀ e ∈ I, u e = κ) (hsrc : Set.InjOn G.src I)
    (hdst : Set.InjOn G.dst I) {h : ℝ} (hh : 0 < h) (hhp : h ≤ openProb κ) (x : V) :
    bitMean (fun e ↦ u e) (fun ω ↦ |excessOpen G (openProb κ) I x ω| *
      share G h (openBonds ω) x) ≤ 4 * √(openProb κ * h) := by
  set p := (openProb κ : ℝ) with hp
  have hp₀ : 0 < p := hh.trans_le hhp
  set s := √(h / p) with hs
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (div_pos hh hp₀)
  have hs₁ : |s| ≤ 1 := by
    rw [abs_of_pos hs₀]
    exact Real.sqrt_le_one.mpr ((div_le_one hp₀).mpr hhp)
  have hsq : s ^ 2 = h / p := Real.sq_sqrt (div_pos hh hp₀).le
  have hps : p * s = √(p * h) := by
    rw [hs, ← Real.sqrt_sq hp₀.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp₀.le]
    congr 1
    field_simp
  have hhs : h / s = √(p * h) := by
    rw [← hps, div_eq_iff hs₀.ne', mul_assoc, ← sq, hsq, mul_div_cancel₀ _ hp₀.ne']
  let P (t : ℝ) (ω : E → Bool) : ℝ :=
    Real.exp (t * excessOpen G p I x ω - p * t ^ 2 * #(touched G I x ω))
  have hu : 0 ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2
  have hpt (ω : E → Bool) : |excessOpen G p I x ω| * share G h (openBonds ω) x ≤
      2 * (p * s) + h / s * (P s ω + P (-s) ω) := by
    set D := excessOpen G p I x ω
    set T : ℝ := (#(touched G I x ω) : ℝ) with hT
    set n := size G (openBonds ω) x with hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (size_pos G _ x)
    have hTn : T ≤ 2 * n := by
      rw [hT]
      exact_mod_cast card_touched_le G hsrc hdst x ω
    have hw₀ := share_nonneg G hh.le (openBonds ω) x
    have hw₁ : share G h (openBonds ω) x ≤ h := by
      rw [share, div_le_iff₀ hn₀]
      exact hit_le n
    have hw₂ : T * share G h (openBonds ω) x ≤ 2 := by
      rw [share, ← mul_div_assoc, div_le_iff₀ hn₀]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hit_mem_Icc hh.le n).2).trans hTn
    have hexp : s * |D| ≤ p * s ^ 2 * T + (P s ω + P (-s) ω) := by
      have h₁ : s * D - p * s ^ 2 * T ≤ P s ω := (Real.add_one_le_exp _).trans' (by linarith)
      have h₂ : -s * D - p * (-s) ^ 2 * T ≤ P (-s) ω :=
        (Real.add_one_le_exp _).trans' (by linarith)
      have h₃ : 0 < P s ω := Real.exp_pos _
      have h₄ : 0 < P (-s) ω := Real.exp_pos _
      rcases abs_cases D with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    have hP : 0 ≤ P s ω + P (-s) ω := (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
    calc |D| * share G h (openBonds ω) x
        = s * |D| * share G h (openBonds ω) x / s := by field_simp
      _ ≤ (p * s ^ 2 * T + (P s ω + P (-s) ω)) * share G h (openBonds ω) x / s := by gcongr
      _ = p * s * (T * share G h (openBonds ω) x) +
          share G h (openBonds ω) x / s * (P s ω + P (-s) ω) := by field_simp
      _ ≤ p * s * 2 + h / s * (P s ω + P (-s) ω) := by gcongr
      _ = _ := by ring
  refine (bitMean_le hu hpt).trans ?_
  rw [bitMean_add, bitMean_const, bitMean_const_mul, bitMean_add, hps, hhs]
  have h₁ := mean_exp_le G hI hs₁ x
  have h₂ := mean_exp_le G hI (s := -s) (by rwa [abs_neg]) x
  have h₃ : √(p * h) * (bitMean (fun e ↦ (u e : ℝ)) (P s) + bitMean (fun e ↦ (u e : ℝ)) (P (-s))) ≤
      √(p * h) * 2 := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- **Edges between large clusters.** Let the edges of `I` be open with probability `p`, and let
every vertex be the first end of at most one of them, and the second end of at most one. Then the
sum over the edges of `I` of the means of `(1 - exp (-h |C|)) (1 - exp (-h |C'|))` for the clusters
`C ≠ C'` of its ends is at most `4 √(h / p)` times the number of vertices, if `0 < h ≤ p`. -/
theorem sum_separate_le (hI : ∀ e ∈ I, u e = κ) (hsrc : Set.InjOn G.src I)
    (hdst : Set.InjOn G.dst I) {h : ℝ} (hh : 0 < h) (hhp : h ≤ openProb κ) :
    openProb κ * ∑ e ∈ I, bitMean (fun e ↦ u e) (fun ω ↦ gap G h (openBonds ω) e) ≤
      Fintype.card V * (4 * √(openProb κ * h)) := by
  set p := (openProb κ : ℝ) with hp
  have hu : 0 ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2
  have hswap (ω : E → Bool) : ∑ e ∈ I, dev p (ω e) * ends G h (openBonds ω) e =
      ∑ x, excessOpen G p I x ω * share G h (openBonds ω) x := by
    simp only [ends, excessOpen, touched, mul_sum, sum_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  calc _ = -∑ e ∈ I, bitMean (fun e ↦ u e)
        (fun ω ↦ dev p (ω e) * ends G h (openBonds ω) e) := by
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun e he ↦ ?_
        have := mean_dev_mul_ends G h u e
        rw [hI e he] at this
        rw [this, neg_neg]
    _ = ∑ x, bitMean (fun e ↦ u e)
        (fun ω ↦ -1 * (excessOpen G p I x ω * share G h (openBonds ω) x)) := by
        rw [← bitMean_sum]
        simp only [hswap, bitMean_const_mul]
        rw [bitMean_sum, ← mul_sum, neg_one_mul]
    _ ≤ ∑ _x : V, 4 * √(p * h) := by
        refine sum_le_sum fun x _ ↦ (bitMean_le hu fun ω ↦ ?_).trans
          (mean_abs_mul_share_le G hI hsrc hdst hh hhp x)
        rw [neg_one_mul, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (share_nonneg G hh.le _ x)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Separate
end StatMech.Excess
