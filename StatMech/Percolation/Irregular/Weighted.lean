module

public import StatMech.Percolation.PowersOfTwo.Separate

/-!
# Edges between clusters of large weight

Give every vertex of a finite network a weight `ν v ≥ 0`. Let `I` be a set of edges such that the
edges of `I` at `v` have total probability at most `κ ν v`. An edge of `I` that joins two different
clusters is closed, although it had a chance to be open. So the mean number of such edges between
two clusters of large weight is small. The proof is the one for one distance and equal weights: an
identity for a sum over the clusters, and an exponential moment from the exploration of a cluster.

* `sum_gap_le`: the bound for weighted vertices.
* `sum_separate_le_of_degree`: the case `ν = 1`, where the weight of a cluster is its size.

This is Lemma 2.3 of Y. R. Pei, *Continuity for one-dimensional percolation with irregular
couplings heavier than the inverse square*, <https://doi.org/10.5281/zenodo.25610510>, in the
tradition of M. Aizenman, H. Kesten and C. M. Newman.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Weighted
open Separate (Touch dev touched)

variable {V E : Type*} [Fintype V] (G : Network V E) (ν : V → ℝ)

/-! ### The weight of a cluster -/

/-- The weight of the cluster of `x`. -/
def mass (A : Finset E) (x : V) : ℝ := ∑ y with G.Linked A x y, ν y

/-- The function `1 - exp (-h t)`. -/
def hit (h t : ℝ) : ℝ := 1 - Real.exp (-(h * t))

/-- The share of the vertex `x` in the term `1 - exp (-h ν(C))` of its cluster `C`. -/
def share (h : ℝ) (A : Finset E) (x : V) : ℝ :=
  ν x * (hit h (mass G ν A x) / mass G ν A x)

/-- The terms of the clusters that `e` touches. -/
def ends (h : ℝ) (A : Finset E) (e : E) : ℝ := ∑ x with Touch G A x e, share G ν h A x

/-- The product of the two terms at the ends of an edge between different clusters. -/
def gap (h : ℝ) (A : Finset E) (e : E) : ℝ :=
  if G.Linked A (G.src e) (G.dst e) then 0
  else hit h (mass G ν A (G.src e)) * hit h (mass G ν A (G.dst e))

theorem hit_nonneg {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 ≤ hit h t :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh ht)))

theorem hit_le_one (h t : ℝ) : hit h t ≤ 1 := sub_le_self _ (Real.exp_pos _).le

theorem hit_le (h t : ℝ) : hit h t ≤ h * t := by
  have := Real.add_one_le_exp (-(h * t))
  unfold hit
  linarith

theorem hit_mono {h s t : ℝ} (hh : 0 ≤ h) (hst : s ≤ t) : hit h s ≤ hit h t :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hst hh))) _

theorem hit_add (h s t : ℝ) : hit h (s + t) = hit h s + hit h t - hit h s * hit h t := by
  unfold hit
  rw [mul_add, neg_add, Real.exp_add]
  ring

variable {ν}

theorem mass_nonneg (hν : ∀ x, 0 ≤ ν x) (A : Finset E) (x : V) : 0 ≤ mass G ν A x :=
  sum_nonneg fun y _ ↦ hν y

theorem mass_eq_of_linked {A : Finset E} {x y : V} (h : G.Linked A x y) :
    mass G ν A x = mass G ν A y := by
  unfold mass
  refine sum_congr (filter_congr fun z _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Network.Linked] at h ⊢
  rw [h]

theorem gap_nonneg (hν : ∀ x, 0 ≤ ν x) {h : ℝ} (hh : 0 ≤ h) (A : Finset E) (e : E) :
    0 ≤ gap G ν h A e := by
  unfold gap
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hit_nonneg hh (mass_nonneg G hν A _)) (hit_nonneg hh (mass_nonneg G hν A _))

theorem sum_share (h : ℝ) (A : Finset E) (x : V) :
    ∑ y with G.Linked A x y, share G ν h A y = hit h (mass G ν A x) := by
  rw [sum_congr rfl fun y hy ↦ by
    rw [share, ← mass_eq_of_linked G (mem_filter.mp hy).2], ← sum_mul]
  change mass G ν A x * _ = _
  rcases eq_or_ne (mass G ν A x) 0 with h₀ | h₀
  · simp [h₀, hit]
  · exact mul_div_cancel₀ _ h₀

theorem ends_of_linked (h : ℝ) {A : Finset E} {e : E} (he : G.Linked A (G.src e) (G.dst e)) :
    ends G ν h A e = hit h (mass G ν A (G.src e)) := by
  rw [← sum_share G h A (G.src e)]
  refine sum_congr (filter_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Touch, Network.Linked] at he ⊢
  rw [← he, or_self, eq_comm]

theorem ends_of_not_linked (h : ℝ) {A : Finset E} {e : E}
    (he : ¬G.Linked A (G.src e) (G.dst e)) :
    ends G ν h A e = hit h (mass G ν A (G.src e)) + hit h (mass G ν A (G.dst e)) := by
  rw [← sum_share G h A (G.src e), ← sum_share G h A (G.dst e), ← sum_union]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    rw [← filter_or]
    refine filter_congr fun x _ ↦ ?_
    simp only [Touch, Network.Linked]
    rw [eq_comm, @eq_comm _ (G.block A x)]
  · refine disjoint_filter.mpr fun x _ h₁ h₂ ↦ he ?_
    simp only [Network.Linked] at h₁ h₂ ⊢
    rw [h₁, h₂]

theorem mass_insert_of_linked (A : Finset E) {e : E} (h : G.Linked A (G.src e) (G.dst e))
    (x : V) : mass G ν (insert e A) x = mass G ν A x := by
  unfold mass
  refine sum_congr (filter_congr fun y _ ↦ ?_) fun _ _ ↦ rfl
  rw [G.linked_insert]
  simp only [Network.Linked] at h ⊢
  constructor
  · rintro (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h'
    · rw [h₁, h, h₂]
    · rw [h₁, ← h, h₂]
  · exact .inl

theorem mass_insert_src {A : Finset E} {e : E} (he : ¬G.Linked A (G.src e) (G.dst e)) :
    mass G ν (insert e A) (G.src e) = mass G ν A (G.src e) + mass G ν A (G.dst e) := by
  unfold mass
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    rw [← filter_or]
    refine filter_congr fun x _ ↦ ?_
    rw [G.linked_insert]
    simp only [Network.Linked] at he ⊢
    tauto
  · refine disjoint_filter.mpr fun x _ h₁ h₂ ↦ he ?_
    simp only [Network.Linked] at h₁ h₂ ⊢
    rw [h₁, h₂]

/-! ### The identity for one edge -/

variable [Fintype E]

theorem mean_dev_mul_ends (h : ℝ) (u : E → ℝ≥0) (e : E) :
    bitMean (fun e ↦ u e) (fun ω ↦ dev (openProb (u e)) (ω e) * ends G ν h (openBonds ω) e) =
      -(openProb (u e) * bitMean (fun e ↦ u e) fun ω ↦ gap G ν h (openBonds ω) e) := by
  rw [Separate.bitMean_split u e, Separate.bitMean_split u e fun ω ↦ gap G ν h (openBonds ω) e,
    ← bitMean_const_mul, ← neg_one_mul, ← bitMean_const_mul]
  congr 1
  funext ω
  set A := openBonds (Function.update ω e false) with hA
  have ht : openBonds (Function.update ω e true) = insert e A := by
    rw [hA, ← openBonds_update, Function.update_idem]
  have hl : G.Linked (insert e A) (G.src e) (G.dst e) := G.edge_linked _ (mem_insert_self e A)
  rw [ht, ends_of_linked G h hl, gap, ite_eq_left hl]
  simp only [Function.update_self, dev, ite_true, Bool.false_eq_true, ite_false]
  by_cases he : G.Linked A (G.src e) (G.dst e)
  · rw [mass_insert_of_linked G A he, ends_of_linked G h he, gap, ite_eq_left he]
    ring
  · rw [mass_insert_src G he, hit_add, ends_of_not_linked G h he, gap, ite_eq_right he]
    ring

/-! ### Exploration of a cluster -/

/-- The number of open edges among those of `I` that touch the cluster of `x`, minus its mean. -/
def excessOpen (u : E → ℝ≥0) (I : Finset E) (x : V) (ω : E → Bool) : ℝ :=
  ∑ e ∈ touched G I x ω, dev (openProb (u e)) (ω e)

/-- The total probability of the edges of `I` that touch the cluster of `x`. -/
def reachSum (u : E → ℝ≥0) (I : Finset E) (x : V) (ω : E → Bool) : ℝ :=
  ∑ e ∈ touched G I x ω, (openProb (u e) : ℝ)

omit [Fintype V] in
/-- The exponential moment of the touched edges, by exploration. -/
theorem mean_exp_le (u : E → ℝ≥0) (I : Finset E) {s : ℝ} (hs : |s| ≤ 1) (x : V) :
    bitMean (fun e ↦ u e) (fun ω ↦ Real.exp (s * excessOpen G u I x ω -
      s ^ 2 * reachSum G u I x ω)) ≤ 1 := by
  let p (e : E) : ℝ := openProb (u e)
  have hp₀ (e : E) : 0 ≤ p e := (openProb (u e)).2.1
  have hp₁ (e : E) : 0 ≤ 1 - p e := sub_nonneg.mpr (openProb (u e)).2.2
  let Z (e : E) : ℝ := p e * Real.exp (s * dev (p e) true) +
    (1 - p e) * Real.exp (s * dev (p e) false)
  have hZ₀ (e : E) : 0 < Z e := by
    rcases (hp₀ e).eq_or_lt with h | h
    · simp only [Z, ← h]
      simp [Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (Real.exp_pos _))
        (mul_nonneg (hp₁ e) (Real.exp_pos _).le)
  have key := RandomCurrent.GGR.stopped_prod I
    (fun e ↦ Weight.bernoulli (openProb (u e))) (fun e b ↦ Real.exp (s * dev (p e) b) / Z e)
    (fun e _ ↦ by
      rw [Weight.bernoulli_expect, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_self (hZ₀ e).ne')
    (touched G I x) (fun b ↦ filter_subset _ _) fun b b' h ↦ Separate.touched_eq_of_agree G h
  rw [Separate.bitMean_eq_expect, ← key]
  refine Weight.expect_mono _ fun ω ↦ ?_
  rw [excessOpen, reachSum, mul_sum, mul_sum, ← sum_sub_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun e _ ↦ (Real.exp_pos _).le) fun e _ ↦ ?_
  rw [Real.exp_sub, mul_comm (s ^ 2)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (hZ₀ e) (Separate.exp_dev_le (hp₀ e) hs)

/-! ### The bound -/

variable {u : E → ℝ≥0} {I : Finset E} {κ h : ℝ}

theorem reachSum_le
    (hκ : ∀ v, ∑ e ∈ I with G.src e = v ∨ G.dst e = v, (openProb (u e) : ℝ) ≤ κ * ν v)
    (x : V) (ω : E → Bool) : reachSum G u I x ω ≤ κ * mass G ν (openBonds ω) x := by
  have hp₀ (e : E) : (0 : ℝ) ≤ openProb (u e) := (openProb (u e)).2.1
  rw [mass, mul_sum]
  refine le_trans ?_ (sum_le_sum fun y _ ↦ hκ y)
  simp only [sum_filter (s := I)]
  rw [sum_comm, reachSum, touched, sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  have hterm (y : V) : 0 ≤ if G.src e = y ∨ G.dst e = y then (openProb (u e) : ℝ) else 0 := by
    split_ifs
    exacts [hp₀ e, le_rfl]
  by_cases ht : Touch G (openBonds ω) x e
  · rw [ite_eq_left ht]
    rcases ht with ht | ht
    · refine le_trans (le_of_eq ?_) (single_le_sum (fun y _ ↦ hterm y)
        (mem_filter.mpr ⟨mem_univ (G.src e), ht⟩))
      rw [ite_eq_left (.inl rfl)]
    · refine le_trans (le_of_eq ?_) (single_le_sum (fun y _ ↦ hterm y)
        (mem_filter.mpr ⟨mem_univ (G.dst e), ht⟩))
      rw [ite_eq_left (.inr rfl)]
  · rw [ite_eq_right ht]
    exact sum_nonneg fun y _ ↦ hterm y

omit [Fintype E] in
theorem share_nonneg (hν : ∀ x, 0 ≤ ν x) (hh : 0 ≤ h) (A : Finset E) (x : V) :
    0 ≤ share G ν h A x :=
  mul_nonneg (hν x) (div_nonneg (hit_nonneg hh (mass_nonneg G hν A x)) (mass_nonneg G hν A x))

/-- The mean of `|D(C)| (1 - exp (-h ν(C))) / ν(C)` for the cluster `C` of `x`. -/
theorem mean_abs_mul_share_le (hν : ∀ x, 0 ≤ ν x) (hh : 0 < h) (hhκ : h ≤ κ)
    (hκ : ∀ v, ∑ e ∈ I with G.src e = v ∨ G.dst e = v, (openProb (u e) : ℝ) ≤ κ * ν v) (x : V) :
    bitMean (fun e ↦ u e) (fun ω ↦ |excessOpen G u I x ω| * share G ν h (openBonds ω) x) ≤
      ν x * (3 * √(κ * h)) := by
  have hκ₀ : 0 < κ := hh.trans_le hhκ
  set s := √(h / κ) with hs
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (div_pos hh hκ₀)
  have hs₁ : |s| ≤ 1 := by
    rw [abs_of_pos hs₀]
    exact Real.sqrt_le_one.mpr ((div_le_one hκ₀).mpr hhκ)
  have hsq : s ^ 2 = h / κ := Real.sq_sqrt (div_pos hh hκ₀).le
  have hκs : κ * s = √(κ * h) := by
    rw [hs, ← Real.sqrt_sq hκ₀.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ₀.le]
    congr 1
    field_simp
  have hhs : h / s = √(κ * h) := by
    rw [← hκs, div_eq_iff hs₀.ne', mul_assoc, ← sq, hsq, mul_div_cancel₀ _ hκ₀.ne']
  let P (t : ℝ) (ω : E → Bool) : ℝ :=
    Real.exp (t * excessOpen G u I x ω - t ^ 2 * reachSum G u I x ω)
  have hu : 0 ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2
  have hpt (ω : E → Bool) : |excessOpen G u I x ω| * share G ν h (openBonds ω) x ≤
      ν x * (κ * s) + ν x * (h / s) * (P s ω + P (-s) ω) := by
    set D := excessOpen G u I x ω
    set T := reachSum G u I x ω
    set m := mass G ν (openBonds ω) x
    have hm : 0 ≤ m := mass_nonneg G hν _ x
    have hTm : T ≤ κ * m := reachSum_le G hκ x ω
    set c := hit h m / m
    have hc₀ : 0 ≤ c := div_nonneg (hit_nonneg hh.le hm) hm
    have hc₁ : c ≤ h := div_le_of_le_mul₀ hm hh.le (hit_le h m)
    have hc₂ : m * c ≤ 1 := by
      rcases hm.eq_or_lt with h₀ | h₀
      · rw [← h₀, zero_mul]
        exact zero_le_one
      · exact (mul_div_cancel₀ _ h₀.ne').trans_le (hit_le_one h m)
    have hP : 0 ≤ P s ω + P (-s) ω := (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hexp : s * |D| ≤ s ^ 2 * T + (P s ω + P (-s) ω) := by
      have h₁ : s * D - s ^ 2 * T ≤ P s ω := (Real.add_one_le_exp _).trans' (by linarith)
      have h₂ : -s * D - (-s) ^ 2 * T ≤ P (-s) ω :=
        (Real.add_one_le_exp _).trans' (by linarith)
      have h₃ : 0 < P s ω := Real.exp_pos _
      have h₄ : 0 < P (-s) ω := Real.exp_pos _
      rcases abs_cases D with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    have h₁ : |D| * c ≤ κ * s + h / s * (P s ω + P (-s) ω) := by
      calc |D| * c = s * |D| * c / s := by field_simp
        _ ≤ (s ^ 2 * (κ * m) + (P s ω + P (-s) ω)) * c / s := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp.trans ?_) hc₀)
              hs₀.le
            exact add_le_add_left (mul_le_mul_of_nonneg_left hTm (sq_nonneg s)) _
        _ = κ * s * (m * c) + c / s * (P s ω + P (-s) ω) := by field_simp
        _ ≤ κ * s * 1 + h / s * (P s ω + P (-s) ω) := by gcongr
        _ = _ := by ring
    calc |D| * (ν x * c) = ν x * (|D| * c) := by ring
      _ ≤ ν x * (κ * s + h / s * (P s ω + P (-s) ω)) := mul_le_mul_of_nonneg_left h₁ (hν x)
      _ = _ := by ring
  refine (bitMean_le hu hpt).trans ?_
  rw [bitMean_add, bitMean_const, bitMean_const_mul, bitMean_add, hκs, hhs]
  have h₁ := mean_exp_le G u I hs₁ x
  have h₂ := mean_exp_le G u I (s := -s) (by rwa [abs_neg]) x
  have h₃ : ν x * √(κ * h) *
      (bitMean (fun e ↦ (u e : ℝ)) (P s) + bitMean (fun e ↦ (u e : ℝ)) (P (-s))) ≤
      ν x * √(κ * h) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hν x) (Real.sqrt_nonneg _))
  linarith

/-- **Edges between clusters of large weight.** At each vertex `v` the edges of `I` have total
probability at most `κ ν v`. An edge between two different clusters `C` and `C'` counts
`(1 - exp (-h ν(C))) (1 - exp (-h ν(C')))`. -/
theorem sum_gap_le (hν : ∀ x, 0 ≤ ν x) (hh : 0 < h) (hhκ : h ≤ κ)
    (hκ : ∀ v, ∑ e ∈ I with G.src e = v ∨ G.dst e = v, (openProb (u e) : ℝ) ≤ κ * ν v) :
    ∑ e ∈ I, (openProb (u e) : ℝ) *
        bitMean (fun e ↦ u e) (fun ω ↦ gap G ν h (openBonds ω) e) ≤
      (∑ x, ν x) * (3 * √(κ * h)) := by
  have hu : 0 ≤ fun e ↦ (u e : ℝ) := fun e ↦ (u e).2
  have hswap (ω : E → Bool) :
      ∑ e ∈ I, dev (openProb (u e)) (ω e) * ends G ν h (openBonds ω) e =
      ∑ x, excessOpen G u I x ω * share G ν h (openBonds ω) x := by
    simp only [ends, excessOpen, touched, mul_sum, sum_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  calc _ = -∑ e ∈ I, bitMean (fun e ↦ u e)
        (fun ω ↦ dev (openProb (u e)) (ω e) * ends G ν h (openBonds ω) e) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun e _ ↦ by rw [mean_dev_mul_ends G h u e, neg_neg]
    _ = ∑ x, bitMean (fun e ↦ u e)
        (fun ω ↦ -1 * (excessOpen G u I x ω * share G ν h (openBonds ω) x)) := by
        rw [← bitMean_sum]
        simp only [hswap, bitMean_const_mul]
        rw [bitMean_sum, ← mul_sum, neg_one_mul]
    _ ≤ ∑ x, ν x * (3 * √(κ * h)) := by
        refine sum_le_sum fun x _ ↦ (bitMean_le hu fun ω ↦ ?_).trans
          (mean_abs_mul_share_le G hν hh hhκ hκ x)
        rw [neg_one_mul, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (share_nonneg G hν hh.le _ x)
    _ = _ := (sum_mul _ _ _).symm

end Weighted

/-- **Edges between large clusters** (Lemma 2.3, for any finite network). The edge `e` is open with
probability `p e`, and at each vertex the edges of `I` have total probability at most `κ`. An edge
that joins two different clusters `C` and `C'` counts `(1 - exp (-h |C|)) (1 - exp (-h |C'|))`. The
sum of `p e` times the mean count over `e ∈ I` is at most `4 √(κ h)` times the number of vertices.
The library has this for equal probabilities and at most two edges of `I` at a vertex. -/
theorem sum_separate_le_of_degree {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)
    (u : E → ℝ≥0) (I : Finset E) {κ h : ℝ} (hh : 0 < h) (hhκ : h ≤ κ)
    (hκ : ∀ v, ∑ e ∈ I with G.src e = v ∨ G.dst e = v, (openProb (u e) : ℝ) ≤ κ) :
    ∑ e ∈ I, (openProb (u e) : ℝ) *
        bitMean (fun e ↦ u e) (fun ω ↦ Separate.gap G h (openBonds ω) e) ≤
      Fintype.card V * (4 * √(κ * h)) := by
  have hmass (A : Finset E) (x : V) : Weighted.mass G (fun _ ↦ 1) A x = size G A x := by
    rw [Weighted.mass, sum_const, nsmul_eq_mul, mul_one, size]
  have hgap (A : Finset E) (e : E) : Weighted.gap G (fun _ ↦ 1) h A e = Separate.gap G h A e := by
    simp only [Weighted.gap, Separate.gap, hmass]
    rfl
  have key := Weighted.sum_gap_le G (ν := fun _ ↦ 1) (u := u) (I := I) (fun _ ↦ zero_le_one) hh
    hhκ (by simpa only [mul_one] using hκ)
  simp only [hgap] at key
  refine key.trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    (Nat.cast_nonneg _)

end StatMech.Excess
