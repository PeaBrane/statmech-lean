module

public import StatMech.FK.Separation.Shift
public import StatMech.FK.Separation.Scalar

/-!
# Deletion and contraction at the root

If the rooted inequality holds with an edge at the root closed, for all fields, and with the edge
open, then it holds if the edge is undecided. The field at the other endpoint is shifted so that
both sums on the left are split in the same proportion.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

variable {V E : Type*} [Fintype V] {v : E → ℝ} {G : Network V E}

/-- The sum over the undecided edges `R` of a function of the clusters. -/
abbrev cellSum (v : E → ℝ) (G : Network V E) (C R : Finset E) (F : Finset (Finset V) → ℝ) : ℝ :=
  total v C R fun X ↦ F (G.clusters X)

/-- The inequality between the six partition functions. -/
def Data.Holds (d : Data V) (v : E → ℝ) (G : Network V E) (C R : Finset E) : Prop :=
  cellSum v G C R d.pen * cellSum v G C R d.plus ^ d.a ≤
    cellSum v G C R d.plusT ^ (3 / 5 : ℝ) * cellSum v G C R d.minusT ^ (2 / 5 : ℝ) *
      cellSum v G C R d.minus ^ d.b * cellSum v G C R d.miss ^ (d.t ^ 2)

variable {d : Data V}

/-! ## The first sum, by exploration of the large clusters -/

/-- The weight of the set of all large clusters. -/
def Data.penSet (d : Data V) (U : Finset (Finset V)) : ℝ :=
  if (∀ K ∈ U, d.large K ∧ ¬ d.hits K) ∧ d.sep U then d.q ^ #U else 0

/-- The factor of a small cluster, without the weight `q`. -/
def Data.penRest (d : Data V) (K : Finset V) : ℝ :=
  if d.large K then 0 else Real.exp (if d.hits K then -(d.a * d.hSum K) else 0)

theorem pen_eq_peel (C : Finset (Finset V)) :
    d.pen C = peel d.penSet (fun K ↦ d.q * d.penRest K) C := by
  have hsub : C.filter d.large ⊆ C := filter_subset _ _
  rw [peel, sum_eq_single_of_mem (C.filter d.large) (mem_powerset.mpr hsub)]
  · have h₁ : d.sep (C.filter d.large) ↔ d.sep C := by
      constructor
      · rintro ⟨K, hK, hKl, L, hL, h⟩
        exact ⟨K, hsub hK, hKl, L, hsub hL, h⟩
      · rintro ⟨K, hK, hKl, L, hL, hne, hLl, h⟩
        exact ⟨K, mem_filter.mpr ⟨hK, hKl⟩, hKl, L, mem_filter.mpr ⟨hL, hLl⟩, hne, hLl, h⟩
    have h₂ : (∀ K ∈ C.filter d.large, d.large K ∧ ¬ d.hits K) ↔ d.clear C := by
      constructor
      · exact fun h K hK hKl ↦ (h K (mem_filter.mpr ⟨hK, hKl⟩)).2
      · exact fun h K hK ↦ ⟨(mem_filter.mp hK).2, h K (hsub hK) (mem_filter.mp hK).2⟩
    unfold Data.pen Data.penSet
    simp only [h₁, h₂, and_comm (a := d.sep C)]
    split_ifs with h
    · rw [← prod_sdiff hsub, mul_comm, ← prod_const]
      congr 1
      · refine prod_congr rfl fun K hK ↦ ?_
        rw [Data.penFactor, ite_eq_right (h.1 K (hsub hK) (mem_filter.mp hK).2), Real.exp_zero,
          mul_one]
      · refine prod_congr rfl fun K hK ↦ ?_
        obtain ⟨hK, hK'⟩ := mem_sdiff.mp hK
        rw [Data.penFactor, Data.penRest,
          ite_eq_right (c := d.large K) fun hl ↦ hK' (mem_filter.mpr ⟨hK, hl⟩)]
    · rw [zero_mul]
  · intro U hU hne
    by_cases h : ∀ K ∈ U, d.large K
    · -- Some large cluster is not in `U`.
      obtain ⟨K, hK, hKU⟩ : ∃ K ∈ C.filter d.large, K ∉ U := by
        by_contra! hall
        exact hne (Subset.antisymm
          (fun K hK ↦ mem_filter.mpr ⟨mem_powerset.mp hU hK, h K hK⟩) hall)
      obtain ⟨hK, hKl⟩ := mem_filter.mp hK
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hK, hKU⟩), mul_zero]
      rw [Data.penRest, ite_eq_left hKl, mul_zero]
    · rw [Data.penSet, ite_eq_right fun h' ↦ h fun K hK ↦ (h'.1 K hK).1, zero_mul]

section FirstBound
variable (h : d.Valid)
include h

omit [Fintype V] in
theorem penRest_empty : d.penRest ∅ = 1 := by
  have h₁ : ¬ d.large ∅ := by simpa [Data.large] using h.n_pos
  have h₂ : ¬ d.hits ∅ := by simp [Data.hits]
  rw [Data.penRest, ite_eq_right h₁, ite_eq_right h₂, Real.exp_zero]

omit h [Fintype V] in
theorem penRest_nonneg (K : Finset V) : 0 ≤ d.penRest K := by
  unfold Data.penRest
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _
  · exact Real.exp_nonneg _

omit [Fintype V] in
theorem penRest_union {K L : Finset V} (hKL : Disjoint K L) :
    d.penRest (K ∪ L) ≤ d.penRest K * d.penRest L := by
  by_cases hl : d.large (K ∪ L)
  · rw [Data.penRest, ite_eq_left hl]
    exact mul_nonneg (penRest_nonneg K) (penRest_nonneg L)
  have hK : ¬ d.large K := fun h' ↦ hl (h.large_mono subset_union_left h')
  have hL : ¬ d.large L := fun h' ↦ hl (h.large_mono subset_union_right h')
  rw [Data.penRest, Data.penRest, Data.penRest, ite_eq_right hl, ite_eq_right hK,
    ite_eq_right hL, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum : d.hSum (K ∪ L) = d.hSum K + d.hSum L := sum_union hKL
  have hK₀ := mul_nonneg h.a_pos.le (h.hSum_nonneg K)
  have hL₀ := mul_nonneg h.a_pos.le (h.hSum_nonneg L)
  have hhits : d.hits (K ∪ L) ↔ d.hits K ∨ d.hits L := by
    simp only [Data.hits, mem_union]
    constructor
    · rintro ⟨x, hx | hx, hS⟩
      · exact .inl ⟨x, hx, hS⟩
      · exact .inr ⟨x, hx, hS⟩
    · rintro (⟨x, hx, hS⟩ | ⟨x, hx, hS⟩)
      · exact ⟨x, .inl hx, hS⟩
      · exact ⟨x, .inr hx, hS⟩
  by_cases h₁ : d.hits K <;> by_cases h₂ : d.hits L <;>
    simp only [hhits, h₁, h₂, or_true, or_false, ite_true, ite_false, hsum] <;> linarith

/-- The factor of a cluster in the sum `plus`, without the weight `q`. -/
def Data.plusRest (d : Data V) (K : Finset V) : ℝ := d.plusFactor K / d.q

omit [Fintype V] in
theorem plusRest_union {s : V} (hs : d.root = some s) {K L : Finset V} (hKL : Disjoint K L) :
    d.plusRest K * d.plusRest L ≤ d.plusRest (K ∪ L) := by
  have hq := h.q_pos
  have hq₁ : 0 ≤ d.q - 1 := by linarith [h.one_le]
  have hH : d.hSum (K ∪ L) = d.hSum K + d.hSum L := sum_union hKL
  have hB : d.bSum (K ∪ L) = d.bSum K + d.bSum L := sum_union hKL
  have hX : 1 ≤ Real.exp (d.hSum K + d.bSum K) :=
    Real.one_le_exp (add_nonneg (h.hSum_nonneg K) (h.bSum_nonneg K))
  have hY : 1 ≤ Real.exp (d.hSum L + d.bSum L) :=
    Real.one_le_exp (add_nonneg (h.hSum_nonneg L) (h.bSum_nonneg L))
  have hXY : Real.exp (d.hSum (K ∪ L) + d.bSum (K ∪ L)) =
      Real.exp (d.hSum K + d.bSum K) * Real.exp (d.hSum L + d.bSum L) := by
    rw [hH, hB, ← Real.exp_add]
    ring_nf
  unfold Data.plusRest Data.plusFactor
  rw [hXY, div_mul_div_comm, div_le_div_iff₀ (by positivity) hq]
  simp only [rooted_iff hs, mem_union]
  set X := Real.exp (d.hSum K + d.bSum K)
  set Y := Real.exp (d.hSum L + d.bSum L)
  have key : 0 ≤ (d.q - 1) * (X - 1) * (Y - 1) :=
    mul_nonneg (mul_nonneg hq₁ (by linarith)) (by linarith)
  by_cases h₁ : s ∈ K
  · have h₂ : s ∉ L := Finset.disjoint_left.mp hKL h₁
    simp only [h₁, h₂, true_or, ite_true, ite_false]
    have : 0 ≤ d.q * d.q * X * ((d.q - 1) * (Y - 1)) :=
      mul_nonneg (by positivity) (mul_nonneg hq₁ (by linarith))
    nlinarith
  · by_cases h₂ : s ∈ L
    · simp only [h₁, h₂, false_or, ite_true, ite_false]
      have : 0 ≤ d.q * d.q * Y * ((d.q - 1) * (X - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg hq₁ (by linarith))
      nlinarith
    · simp only [h₁, h₂, or_self, ite_false]
      have := mul_nonneg hq.le key
      nlinarith

/-- In the first sum the edge at the root is open with a smaller probability than in the sum
`plus`. -/
theorem pen_mul_plus_le (hv : ∀ e, 0 ≤ v e) {s : V} (hs : d.root = some s) (hsS : s ∈ d.S)
    {C R : Finset E} {e : E} (he : G.Linked C s (G.src e) ∨ G.Linked C s (G.dst e)) :
    cellSum v G (insert e C) R d.pen * cellSum v G C R d.plus ≤
      cellSum v G C R d.pen * cellSum v G (insert e C) R d.plus := by
  have hq := h.q_pos
  have hrest : ∀ K, 0 ≤ d.plusRest K := fun K ↦ div_nonneg (h.plusFactor_pos K).le hq.le
  have key := peel_mul_le_of_weight (v := v) (G := G) hv h.one_le (R := R)
    (subset_insert e C) (a := d.penSet) (g₁ := d.penRest) (g₃ := d.penRest)
    (u₂ := d.plusRest) (u₄ := d.plusRest)
    (fun U ↦ by unfold Data.penSet; split_ifs <;> positivity)
    penRest_nonneg penRest_nonneg (penRest_empty h) (penRest_empty h) hrest hrest ?_ ?_
  · have e₁ : ∀ C, d.plus C = ∏ K ∈ C, d.q * d.plusRest K := fun C ↦
      prod_congr rfl fun K _ ↦ (mul_div_cancel₀ _ hq.ne').symm
    simp only [cellSum, pen_eq_peel, e₁]
    exact key
  · -- The explored clusters do not contain the root, so the edge does not touch them.
    intro U hU A hUA e' he'
    obtain rfl : e' = e := by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp he'
      exact (mem_insert.mp h₁).resolve_right h₂
    have hgood : ∀ K ∈ U, ¬ d.hits K := by
      by_contra hcon
      exact hU (ite_eq_right fun h' ↦ hcon fun K hK ↦ (h'.1 K hK).2)
    have hC : C ⊆ insert e' C ∪ A := (subset_insert e' C).trans subset_union_left
    have hedge : G.Linked (insert e' C ∪ A) (G.src e') (G.dst e') :=
      G.edge_linked _ (mem_union_left _ (mem_insert_self e' C))
    have hsrc : G.Linked (insert e' C ∪ A) s (G.src e') := by
      rcases he with he | he
      · exact G.linked_mono C hC he
      · exact Eq.trans (G.linked_mono C hC he) (Eq.symm hedge)
    have hout : ∀ x, G.Linked (insert e' C ∪ A) s x → x ∈ (U.biUnion id)ᶜ := by
      intro x hx
      refine mem_compl.mpr fun hxU ↦ ?_
      obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hxU
      refine hgood K hK ⟨s, ?_, hsS⟩
      rw [← (G.isCells _).uniq K (hUA hK) x hxK]
      exact mem_cluster.mpr (Eq.symm hx)
    exact ⟨hout _ hsrc, hout _ (Eq.trans hsrc hedge)⟩
  · intro W X X' Y hX hY
    refine mul_le_mul (prod_clusters_anti (g := fun K ↦ d.penRest (K ∩ W))
      (fun K ↦ penRest_nonneg _) (fun K L hKL ↦ ?_) hX)
      (prod_clusters_mono hrest (fun K L hKL ↦ plusRest_union h hs hKL) subset_union_right)
      (prod_nonneg fun K _ ↦ hrest K) (prod_nonneg fun K _ ↦ penRest_nonneg _)
    rw [union_inter_distrib_right]
    exact penRest_union h (hKL.mono inter_subset_left inter_subset_left)

end FirstBound

/-! ## The step -/

theorem total_shift_eq {C R : Finset E} {e : E} {F F' : Finset E → ℝ} {r : ℝ}
    (h : ∀ X, C ⊆ X → F' X = F X + r * F (insert e X)) :
    total v C R F' = total v C R F + r * total v (insert e C) R F := by
  rw [total_congr h, total_add, total_const_mul]
  congr 2
  exact sum_congr rfl fun A _ ↦ by rw [insert_union]

theorem total_shift_le (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {e : E} {F F' : Finset E → ℝ}
    {r : ℝ} (h : ∀ X, C ⊆ X → F' X ≤ F X + r * F (insert e X)) :
    total v C R F' ≤ total v C R F + r * total v (insert e C) R F := by
  refine (total_mono hv h).trans_eq ?_
  rw [total_add, total_const_mul]
  congr 2
  exact sum_congr rfl fun A _ ↦ by rw [insert_union]

/-- One more open edge at the root joins the cluster of the root and that of the other end. -/
theorem clusters_insert_root {C : Finset E} {s y : V} {e : E}
    (hy : (G.Linked C s (G.src e) ∧ y = G.dst e) ∨ (G.Linked C s (G.dst e) ∧ y = G.src e))
    {X : Finset E} (hX : C ⊆ X) :
    G.clusters (insert e X) = merge (G.clusters X) (G.cluster X s) (G.cluster X y) := by
  rw [clusters_insert]
  rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
  · rw [cluster_eq (G.linked_mono C hX hy)]
  · rw [cluster_eq (G.linked_mono C hX hy), merge, merge, union_comm, erase_right_comm]

omit [Fintype V] in
theorem shift_zero (y : V) : d.shift y 0 = d := by
  cases d
  simp [Data.shift]

/-- Deletion and contraction of an edge at the root. -/
theorem holds_insert (h : d.Valid) (hv : ∀ e, 0 ≤ v e) {s y : V} (hs : d.root = some s)
    (hsS : s ∈ d.S) {C R : Finset E} {e : E} (heR : e ∉ R)
    (hy : (G.Linked C s (G.src e) ∧ y = G.dst e) ∨ (G.Linked C s (G.dst e) ∧ y = G.src e))
    (ih₀ : ∀ x, 0 ≤ x → (d.shift y x).Holds v G C R) (ih₁ : d.Holds v G (insert e C) R) :
    d.Holds v G C (insert e R) := by
  have hins : ∀ F : Finset (Finset V) → ℝ, cellSum v G C (insert e R) F =
      cellSum v G C R F + v e * cellSum v G (insert e C) R F := fun F ↦ total_insert heR
  rcases (hv e).eq_or_lt with hw | hw
  · have := ih₀ 0 le_rfl
    rw [shift_zero] at this
    simpa only [Data.Holds, hins, ← hw, zero_mul, add_zero] using this
  set w := v e
  have hc := fun X ↦ G.isCells X
  have hm := fun X (hX : C ⊆ X) ↦ clusters_insert_root hy hX
  have ha := h.a_pos
  have hb := h.b_pos
  have ht := h.t_pos
  have ht₁ := h.t_le_one
  have pen₀ : 0 ≤ cellSum v G C R d.pen := total_nonneg hv fun X _ ↦ h.pen_nonneg _
  have pen₁ : 0 ≤ cellSum v G (insert e C) R d.pen := total_nonneg hv fun X _ ↦ h.pen_nonneg _
  have plus₀ : 0 < cellSum v G C R d.plus := total_pos hv fun X _ ↦ h.plus_pos _
  have plus₁ : 0 < cellSum v G (insert e C) R d.plus := total_pos hv fun X _ ↦ h.plus_pos _
  have T₁ : 0 ≤ cellSum v G (insert e C) R d.plusT := total_nonneg hv fun X _ ↦ h.plusT_nonneg _
  have N₁ : 0 ≤ cellSum v G (insert e C) R d.minusT :=
    total_nonneg hv fun X _ ↦ h.minusT_nonneg _
  have m₁ : 0 < cellSum v G (insert e C) R d.minus := total_pos hv fun X _ ↦ h.minus_pos _
  have M₀ : 0 ≤ cellSum v G C R d.miss := total_nonneg hv fun X _ ↦ h.miss_nonneg _
  have M₁ : 0 ≤ cellSum v G (insert e C) R d.miss := total_nonneg hv fun X _ ↦ h.miss_nonneg _
  have hfirst := pen_mul_plus_le (v := v) (G := G) h hv hs hsS (C := C) (R := R) (e := e)
    (hy.imp And.left And.left)
  unfold Data.Holds at ih₁ ⊢
  simp only [hins]
  set A₀ := cellSum v G C R d.pen
  set A₁ := cellSum v G (insert e C) R d.pen
  set p₀ := cellSum v G C R d.plus
  set p₁ := cellSum v G (insert e C) R d.plus
  rcases (add_nonneg pen₀ (mul_nonneg hw.le pen₁)).eq_or_lt with hA | hA
  · rw [← hA, zero_mul]
    have := total_nonneg hv (C := C) (R := R) fun X _ ↦ h.plusT_nonneg (G.clusters X)
    have := total_nonneg hv (C := C) (R := R) fun X _ ↦ h.minusT_nonneg (G.clusters X)
    have := total_nonneg hv (C := C) (R := R) fun X _ ↦ (h.minus_pos (G.clusters X)).le
    positivity
  -- The share of the open edge in the first sum fixes the shift `x`.
  set θ := w * A₁ / (A₀ + w * A₁) with hθ
  have hp : 0 < p₀ + w * p₁ := by positivity
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := (div_le_one hA).mpr (by linarith)
  have hθA : θ * (A₀ + w * A₁) = w * A₁ := div_mul_cancel₀ _ hA.ne'
  set u := θ * (p₀ + w * p₁) / p₁ with hu
  have hu₀ : 0 ≤ u := by positivity
  have hup : u * p₁ = θ * (p₀ + w * p₁) := div_mul_cancel₀ _ plus₁.ne'
  have huw : u ≤ w := by
    rw [hu, div_le_iff₀ plus₁, hθ, div_mul_eq_mul_div, div_le_iff₀ hA]
    have := mul_le_mul_of_nonneg_left hfirst hw.le
    linarith
  set x := Real.log (1 + w - u)
  have hx₁ : 1 ≤ 1 + w - u := by linarith
  have hx₀ : 0 ≤ x := Real.log_nonneg hx₁
  have hex : Real.exp x = 1 + w - u := Real.exp_log (by linarith)
  have hh : A₀ * cellSum v G C R (d.shift y x).plus ^ d.a ≤
      cellSum v G C R (d.shift y x).plusT ^ (3 / 5 : ℝ) *
        cellSum v G C R (d.shift y x).minusT ^ (2 / 5 : ℝ) *
        cellSum v G C R (d.shift y x).minus ^ d.b * cellSum v G C R d.miss ^ (d.t ^ 2) :=
    ih₀ x hx₀
  have sp : cellSum v G C R (d.shift y x).plus = (1 - θ) * (p₀ + w * p₁) := by
    rw [cellSum, total_shift_eq (F := fun X ↦ d.plus (G.clusters X)) (e := e)
      (r := Real.exp x - 1) fun X hX ↦ by rw [hm X hX]; exact plus_shift (hc X) hs x, hex]
    linear_combination -hup
  have sm : cellSum v G C R (d.shift y x).minus = cellSum v G C R d.minus +
      (Real.exp (-x) - 1) * cellSum v G (insert e C) R d.minus :=
    total_shift_eq fun X hX ↦ by rw [hm X hX]; exact minus_shift (hc X) hs x
  have sT : cellSum v G C R (d.shift y x).plusT ≤ cellSum v G C R d.plusT +
      (Real.exp (d.t * x) - 1) * cellSum v G (insert e C) R d.plusT :=
    total_shift_le hv fun X hX ↦ by rw [hm X hX]; exact plusT_shift (hc X) hs h hx₀
  have sN : cellSum v G C R (d.shift y x).minusT ≤ cellSum v G C R d.minusT +
      (Real.exp (-(d.t * x)) - 1) * cellSum v G (insert e C) R d.minusT :=
    total_shift_le hv fun X hX ↦ by rw [hm X hX]; exact minusT_shift (hc X) hs h hx₀
  have h' := h.shift y hx₀
  have T₀ := total_nonneg hv (C := C) (R := R) fun X _ ↦ h'.plusT_nonneg (G.clusters X)
  have N₀ := total_nonneg hv (C := C) (R := R) fun X _ ↦ h'.minusT_nonneg (G.clusters X)
  have m₀ := total_nonneg hv (C := C) (R := R) fun X _ ↦ (h'.minus_pos (G.clusters X)).le
  have hxw : Real.exp x ≤ 1 + w := by rw [hex]; linarith
  have hle : ∀ z ≤ x, 0 ≤ 1 + w - Real.exp z := fun z hz ↦
    sub_nonneg.mpr ((Real.exp_le_exp.mpr hz).trans hxw)
  have htx₀ : 0 ≤ d.t * x := mul_nonneg ht.le hx₀
  have wT := hle (d.t * x) (by nlinarith)
  have wN := hle (-(d.t * x)) (by linarith)
  have wm := hle (-x) (by linarith)
  have hweights := weights_le ht ht₁ hw hx₀ hxw
  rw [show 1 + w - Real.exp x = u by rw [hex]; ring] at hweights
  have key := split_step (A := A₀ + w * A₁) (p := p₀ + w * p₁) (a := d.a) (θ := θ) hA.le hp.le
    ha hθ₀ hθ₁ (e := ![3 / 5, 2 / 5, d.b, d.t ^ 2])
    (r₀ := ![cellSum v G C R (d.shift y x).plusT, cellSum v G C R (d.shift y x).minusT,
      cellSum v G C R (d.shift y x).minus, cellSum v G C R d.miss])
    (r₁ := ![(1 + w - Real.exp (d.t * x)) * cellSum v G (insert e C) R d.plusT,
      (1 + w - Real.exp (-(d.t * x))) * cellSum v G (insert e C) R d.minusT,
      (1 + w - Real.exp (-x)) * cellSum v G (insert e C) R d.minus,
      w * cellSum v G (insert e C) R d.miss])
    (r := ![cellSum v G C R d.plusT + w * cellSum v G (insert e C) R d.plusT,
      cellSum v G C R d.minusT + w * cellSum v G (insert e C) R d.minusT,
      cellSum v G C R d.minus + w * cellSum v G (insert e C) R d.minus,
      cellSum v G C R d.miss + w * cellSum v G (insert e C) R d.miss])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [Fin.prod_univ_four, Matrix.cons_val] using key
  · intro j
    fin_cases j
    · norm_num
    · norm_num
    · exact hb
    · exact pow_pos ht 2
  · simp only [Fin.sum_univ_four, Matrix.cons_val, d.a_eq]
    ring
  · intro j
    fin_cases j
    · exact T₀
    · exact N₀
    · exact m₀
    · exact M₀
  · intro j
    fin_cases j
    · exact mul_nonneg wT T₁
    · exact mul_nonneg wN N₁
    · exact mul_nonneg wm m₁.le
    · exact mul_nonneg hw.le M₁
  · intro j
    fin_cases j
    · change cellSum v G C R (d.shift y x).plusT + (1 + w - Real.exp (d.t * x)) *
        cellSum v G (insert e C) R d.plusT ≤
        cellSum v G C R d.plusT + w * cellSum v G (insert e C) R d.plusT
      linarith
    · change cellSum v G C R (d.shift y x).minusT + (1 + w - Real.exp (-(d.t * x))) *
        cellSum v G (insert e C) R d.minusT ≤
        cellSum v G C R d.minusT + w * cellSum v G (insert e C) R d.minusT
      linarith
    · change cellSum v G C R (d.shift y x).minus + (1 + w - Real.exp (-x)) *
        cellSum v G (insert e C) R d.minus ≤
        cellSum v G C R d.minus + w * cellSum v G (insert e C) R d.minus
      linarith
    · exact le_rfl
  · have e₀ : (1 - θ) * (A₀ + w * A₁) = A₀ := by linear_combination -hθA
    rw [e₀, ← sp]
    simpa only [Fin.prod_univ_four, Matrix.cons_val] using hh
  · rw [hθA, ← hup]
    simp only [Fin.prod_univ_four, Matrix.cons_val]
    rw [Real.mul_rpow hu₀ plus₁.le, Real.mul_rpow wT T₁, Real.mul_rpow wN N₁,
      Real.mul_rpow wm m₁.le, Real.mul_rpow hw.le M₁]
    calc _ = w * u ^ d.a * (A₁ * p₁ ^ d.a) := by ring
      _ ≤ _ := mul_le_mul hweights ih₁ (by positivity) (by positivity)
      _ = _ := by unfold Data.b; ring

end StatMech.Separation
