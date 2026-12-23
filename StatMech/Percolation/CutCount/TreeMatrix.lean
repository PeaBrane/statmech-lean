module

public import StatMech.Percolation.CutCount.Defs
public import StatMech.Percolation.CutCount.TreeCauchyBinet
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The matrix-tree theorem

Edges are given by a finite type `E` with two endpoint maps. A square block of the incidence matrix
without the row of one vertex has an integral inverse if its columns connect all vertices, and
determinant zero otherwise. With the Cauchy–Binet formula this counts spanning trees.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace StatMech.CutCount.TreeMatrix

variable {V E : Type*} {G : SimpleGraph V} {s t : E → V}

/-- The edges of `G` are numbered by `E`, and `s e` and `t e` are the endpoints of the edge `e`. -/
structure Orients (G : SimpleGraph V) (s t : E → V) : Prop where
  adj : ∀ e, G.Adj (s e) (t e)
  inj : ∀ e f, s(s e, t e) = s(s f, t f) → e = f
  surj : ∀ x y, G.Adj x y → ∃ e, s(s e, t e) = s(x, y)

/-- The graph with the edges in `S`. -/
def edgeGraph (s t : E → V) (S : Set E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((fun e ↦ s(s e, t e)) '' S)

/-- The edges in `S` connect all vertices. -/
def Connects (s t : E → V) (S : Finset E) : Prop := (edgeGraph s t (S : Set E)).Connected

theorem edgeGraph_adj {S : Set E} {x y : V} :
    (edgeGraph s t S).Adj x y ↔ (∃ e ∈ S, s(s e, t e) = s(x, y)) ∧ x ≠ y := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

/-- The oriented incidence matrix. -/
def inc (s t : E → V) [DecidableEq V] : Matrix V E ℤ :=
  of fun x e ↦ (if t e = x then 1 else 0) - (if s e = x then 1 else 0)

/-- The oriented incidence matrix without the row of `r`. -/
def redInc (s t : E → V) [DecidableEq V] (r : V) : Matrix {v // v ≠ r} E ℤ :=
  (inc s t).submatrix Subtype.val id

section Blocks

variable [DecidableEq V] [Fintype E]

private theorem exists_path_vector [DecidableEq E] {S : Set E} {x y : V}
    (h : (edgeGraph s t S).Reachable x y) :
    ∃ p : E → ℤ, (∀ e ∉ S, p e = 0) ∧
      ∀ z, (inc s t *ᵥ p) z = (if y = z then 1 else 0) - (if x = z then 1 else 0) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨0, by simp, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp, hz⟩ := ih
    obtain ⟨⟨e, he, hs⟩, -⟩ := edgeGraph_adj.mp hbc
    have hS (a : ℤ) : ∀ f ∉ S, (p + a • (Pi.single e 1 : E → ℤ)) f = 0 := by
      intro f hf
      have : f ≠ e := fun h ↦ hf (h ▸ he)
      simp [hp f hf, this]
    have hc (z : V) : (inc s t).col e z =
        (if t e = z then 1 else 0) - (if s e = z then 1 else 0) := rfl
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p + (1 : ℤ) • Pi.single e 1, hS 1, fun z ↦ ?_⟩
      rw [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply, hc, hz, h1, h2,
        smul_eq_mul]
      ring
    · refine ⟨p + (-1 : ℤ) • Pi.single e 1, hS (-1), fun z ↦ ?_⟩
      rw [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply, hc, hz, h1, h2,
        smul_eq_mul]
      ring

/-- If the edges in `S` connect all vertices, the reduced incidence matrix has an integral right
inverse with rows in `S`. -/
theorem exists_right_inverse {S : Set E} (h : (edgeGraph s t S).Connected) (r : V) :
    ∃ P : Matrix E {v // v ≠ r} ℤ, (∀ e ∉ S, ∀ v, P e v = 0) ∧ redInc s t r * P = 1 := by
  classical
  choose p hp hz using fun v ↦ exists_path_vector (h.preconnected r v)
  refine ⟨of fun e v ↦ p v e, fun e he v ↦ hp v e he, ?_⟩
  ext x v
  have h' : (redInc s t r * of fun e (v : {v // v ≠ r}) ↦ p v e) x v = (inc s t *ᵥ p v) x := rfl
  rw [h', hz]
  rw [Matrix.one_apply, ite_eq_right (Ne.symm x.2), sub_zero]
  exact if_congr (by rw [Subtype.ext_iff, eq_comm]) rfl rfl

variable [Fintype V]

omit [Fintype E] in
/-- The columns of the incidence matrix sum to zero. -/
theorem sum_mul_inc (w : V → ℤ) (e : E) : ∑ x, w x * inc s t x e = w (t e) - w (s e) := by
  simp [inc, mul_sub]

omit [Fintype E] in
/-- If the edges in a square block do not connect all vertices, its determinant vanishes. -/
theorem det_eq_zero {r : V} {σ : {v // v ≠ r} → E}
    (h : ¬(edgeGraph s t (Set.range σ)).Connected) : ((redInc s t r).submatrix id σ).det = 0 := by
  classical
  set K := edgeGraph s t (Set.range σ) with hK
  obtain ⟨v, hv⟩ : ∃ v, ¬K.Reachable r v := by
    by_contra! h'
    have : Nonempty V := ⟨r⟩
    exact h ⟨fun x y ↦ (h' x).symm.trans (h' y)⟩
  rw [← exists_vecMul_eq_zero_iff]
  let w : V → ℤ := fun x ↦ if K.Reachable r x then 0 else 1
  refine ⟨fun x ↦ w x, fun h0 ↦ ?_, ?_⟩
  · have hvr : v ≠ r := fun h' ↦ hv (h' ▸ SimpleGraph.Reachable.refl _)
    have := congrFun h0 ⟨v, hvr⟩
    simp [w, hv] at this
  · ext j
    have h1 := sum_mul_inc (s := s) (t := t) w (σ j)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r] at h1
    have h2 : w (t (σ j)) = w (s (σ j)) := by
      by_cases hst : s (σ j) = t (σ j)
      · rw [hst]
      have ha : K.Adj (s (σ j)) (t (σ j)) := edgeGraph_adj.mpr ⟨⟨_, ⟨j, rfl⟩, rfl⟩, hst⟩
      exact if_congr ⟨fun h' ↦ h'.trans ha.reachable.symm, fun h' ↦ h'.trans ha.reachable⟩ rfl rfl
    have h3 : w r = 0 := ite_eq_left (SimpleGraph.Reachable.refl _)
    rw [h2, sub_self, h3, zero_mul, zero_add] at h1
    exact h1

omit [Fintype V] in
/-- A right inverse supported on the edges `σ j` is an inverse of the block of these edges. -/
theorem submatrix_mul_submatrix {κ : Type*} [Fintype κ] {r : V} {σ : κ → E} (hσ : σ.Injective)
    {P : Matrix E {v // v ≠ r} ℤ} (hP : ∀ e ∉ Set.range σ, ∀ v, P e v = 0)
    (h : redInc s t r * P = 1) :
    (redInc s t r).submatrix id σ * P.submatrix σ id = 1 := by
  ext x v
  rw [← h]
  exact Fintype.sum_of_injective σ hσ _ _ (fun e he ↦ by simp [hP e he]) fun _ ↦ rfl

/-- If the edges in a square block connect all vertices, its determinant is `1` or `-1`. -/
theorem isUnit_det {r : V} {σ : {v // v ≠ r} → E} (hσ : σ.Injective)
    (h : (edgeGraph s t (Set.range σ)).Connected) :
    IsUnit ((redInc s t r).submatrix id σ).det := by
  obtain ⟨P, hP, hP'⟩ := exists_right_inverse h r
  have h1 := congrArg det (submatrix_mul_submatrix hσ hP hP')
  rw [det_mul, det_one] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- Square blocks of the reduced incidence matrix have determinant `0`, `1` or `-1`. -/
theorem det_mem {r : V} (σ : {v // v ≠ r} → E) :
    ((redInc s t r).submatrix id σ).det = 0 ∨ ((redInc s t r).submatrix id σ).det = 1 ∨
      ((redInc s t r).submatrix id σ).det = -1 := by
  by_cases hσ : σ.Injective
  · by_cases h : (edgeGraph s t (Set.range σ)).Connected
    · exact Or.inr (Int.isUnit_iff.mp (isUnit_det hσ h))
    · exact Or.inl (det_eq_zero h)
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, σ i = σ j ∧ i ≠ j := by
      simpa [Function.Injective] using hσ
    exact Or.inl (det_zero_of_column_eq hne fun x ↦ by simp [hij])

end Blocks

section Count

theorem Orients.ne (h : Orients G s t) (e : E) : s e ≠ t e := (h.adj e).ne

theorem Orients.edgeSet_edgeGraph (h : Orients G s t) (S : Set E) :
    (edgeGraph s t S).edgeSet = (fun e ↦ s(s e, t e)) '' S := by
  rw [edgeGraph, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ h'
  exact h.ne e (by simpa using h')

theorem Orients.mem_edgeSet_edgeGraph (h : Orients G s t) {S : Set E} {e : E} :
    s(s e, t e) ∈ (edgeGraph s t S).edgeSet ↔ e ∈ S := by
  rw [h.edgeSet_edgeGraph]
  exact ⟨fun ⟨f, hf, h'⟩ ↦ h.inj _ _ h' ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

theorem Orients.edgeGraph_le (h : Orients G s t) (S : Set E) : edgeGraph s t S ≤ G := by
  intro x y hxy
  obtain ⟨⟨e, -, he⟩, -⟩ := edgeGraph_adj.mp hxy
  rw [← SimpleGraph.mem_edgeSet, ← he]
  exact h.adj e

/-- Every subgraph is given by the set of its edges. -/
theorem Orients.edgeGraph_edges (h : Orients G s t) {T : SimpleGraph V} (hT : T ≤ G) :
    edgeGraph s t {e | T.Adj (s e) (t e)} = T := by
  ext x y
  rw [edgeGraph_adj]
  constructor
  · rintro ⟨⟨e, he, hs⟩, -⟩
    rw [← SimpleGraph.mem_edgeSet, ← hs]
    exact he
  · intro hxy
    obtain ⟨e, he⟩ := h.surj x y (hT hxy)
    refine ⟨⟨e, ?_, he⟩, hxy.ne⟩
    rwa [← SimpleGraph.mem_edgeSet, ← he] at hxy

variable [Fintype V]

/-- A connected graph with one edge less than vertices is a tree. -/
theorem Orients.isTree_edgeGraph_iff (h : Orients G s t) (S : Finset E) :
    (edgeGraph s t (S : Set E)).IsTree ↔
      (edgeGraph s t (S : Set E)).Connected ∧ #S + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, h.edgeSet_edgeGraph,
    Nat.card_eq_fintype_card, Set.ncard_image_of_injective _ fun e f ↦ h.inj e f,
    Set.ncard_coe_finset]

open scoped Classical in
/-- Spanning trees are the connecting sets of `|V| - 1` edges. -/
theorem Orients.treeCount_eq [Fintype E] (h : Orients G s t) {k : ℕ} (hk : k + 1 = Fintype.card V) :
    treeCount G =
      #{S ∈ (univ : Finset E).powersetCard k | Connects s t S} := by
  rw [treeCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hiff (S : Finset E) : S ∈ {S ∈ (univ : Finset E).powersetCard k |
      Connects s t S} ↔ (edgeGraph s t (S : Set E)).IsTree := by
    rw [h.isTree_edgeGraph_iff, mem_filter, mem_powersetCard, ← hk, add_left_inj, and_comm]
    simp [Connects]
  have hT {T : SimpleGraph V} (hT : T ≤ G) :
      edgeGraph s t (({e | T.Adj (s e) (t e)} : Finset E) : Set E) = T := by
    simpa using h.edgeGraph_edges hT
  exact Nat.card_congr
    { toFun := fun T ↦ ⟨({e | T.1.Adj (s e) (t e)} : Finset E),
        (hiff _).mpr (by rw [hT T.2.1]; exact T.2.2)⟩
      invFun := fun S ↦ ⟨edgeGraph s t S.1, h.edgeGraph_le _, (hiff _).mp S.2⟩
      left_inv := fun T ↦ Subtype.ext (hT T.2.1)
      right_inv := fun S ↦ by
        ext e
        simpa using h.mem_edgeSet_edgeGraph (S := (S.1 : Set E)) (e := e) }

end Count

section MatrixTree

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem card_ne_add_one (r : V) : Fintype.card {v // v ≠ r} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨r⟩)

/-- The squares of the maximal minors of the reduced incidence matrix are the indicators of the
spanning trees. -/
theorem det_sq [DecidableEq E] {r : V} {S : Finset E} [Decidable (Connects s t S)]
    (e : {v // v ≠ r} ≃ S) :
    ((redInc s t r).submatrix id fun i ↦ (e i).1).det ^ 2 = if Connects s t S then 1 else 0 := by
  have hr : Set.range (fun i ↦ (e i).1) = (S : Set E) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hi : Function.Injective fun i ↦ (e i).1 := Subtype.val_injective.comp e.injective
  split_ifs with h
  · exact Int.isUnit_sq (isUnit_det hi (by rwa [hr]))
  · rw [det_eq_zero (by rwa [hr]), zero_pow two_ne_zero]

/-- The Gram determinant of the reduced incidence matrix counts spanning trees. -/
theorem Orients.det_redInc_mul_transpose (h : Orients G s t) (r : V) :
    (redInc s t r * (redInc s t r)ᵀ).det = treeCount G := by
  classical
  rw [TreeCauchyBinet.det_mul_transpose_eq_sum, h.treeCount_eq (card_ne_add_one r), card_filter,
    Nat.cast_sum, ← sum_attach (univ.powersetCard _)]
  exact sum_congr rfl fun S _ ↦ by rw [det_sq]; push_cast; rfl

variable [DecidableRel G.Adj]

/-- The Laplacian is the Gram matrix of the oriented incidence matrix. -/
theorem Orients.inc_mul_transpose (h : Orients G s t) : inc s t * (inc s t)ᵀ = G.lapMatrix ℤ := by
  have hoff {x y : V} (hxy : x ≠ y) : (inc s t * (inc s t)ᵀ) x y = G.lapMatrix ℤ x y := by
    have h1 (e : E) : inc s t x e * inc s t y e = -if s(s e, t e) = s(x, y) then 1 else 0 := by
      have := h.ne e
      simp only [inc, of_apply, Sym2.eq_iff]
      grind
    have h2 : ∑ e, (if s(s e, t e) = s(x, y) then 1 else 0 : ℤ) = if G.Adj x y then 1 else 0 := by
      split_ifs with ha
      · obtain ⟨e, he⟩ := h.surj x y ha
        rw [sum_eq_single e (fun f _ hf ↦ ite_eq_right fun h' ↦ hf (h.inj f e (h'.trans he.symm)))
          (by simp), ite_eq_left he]
      · refine sum_eq_zero fun e _ ↦ ite_eq_right fun h' ↦ ha ?_
        rw [← SimpleGraph.mem_edgeSet, ← h']
        exact h.adj e
    rw [Matrix.mul_apply]
    simp only [transpose_apply, h1, sum_neg_distrib, h2]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hxy]
  have hrow (x : V) : ∑ y, (inc s t * (inc s t)ᵀ) x y = ∑ y, G.lapMatrix ℤ x y := by
    have h1 := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := ℤ)) x
    have h2 (e : E) : ∑ y, inc s t y e = 0 := by simpa using sum_mul_inc (s := s) (t := t) 1 e
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h1
    simp only [Matrix.mul_apply, transpose_apply]
    rw [h1, sum_comm]
    simp only [← mul_sum, h2, mul_zero, sum_const_zero]
  ext x y
  rcases ne_or_eq x y with hxy | rfl
  · exact hoff hxy
  · have := hrow x
    rw [Fintype.sum_eq_add_sum_compl x, Fintype.sum_eq_add_sum_compl x,
      sum_congr rfl fun y hy ↦ hoff (by simpa [eq_comm] using hy)] at this
    exact add_right_cancel this

end MatrixTree

private theorem mk_out (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

/-- Every graph can be oriented. -/
theorem orients_out (G : SimpleGraph V) :
    Orients G (fun e : G.edgeSet ↦ (Quot.out e.1).1) fun e ↦ (Quot.out e.1).2 where
  adj e := by
    rw [← SimpleGraph.mem_edgeSet, mk_out]
    exact e.2
  inj e f h := Subtype.ext (by rwa [mk_out, mk_out] at h)
  surj x y h := ⟨⟨s(x, y), h⟩, mk_out _⟩

/-- **The matrix-tree theorem.** The determinant of the Laplacian without the row and the column of
one vertex is the number of spanning trees. -/
theorem det_lapMatrix_submatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      treeCount G := by
  classical
  rw [← (orients_out G).inc_mul_transpose, ← (orients_out G).det_redInc_mul_transpose r]
  rfl

end StatMech.CutCount.TreeMatrix
