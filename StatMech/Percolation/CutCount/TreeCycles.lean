module

public import StatMech.Percolation.CutCount.TreeMatrix

/-!
# Integral cycles and spanning trees

The fundamental cycles of a spanning tree form an integral basis of the cycles of a finite graph.
Their Gram determinant is the number of spanning trees, and no other independent family of integral
cycles of the same size has a smaller one.
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace StatMech.CutCount.TreeCycles
open TreeMatrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {s t : E → V} {r : V} {T : Finset E} {c : Matrix E E ℤ}

/-- The column `e` of `c` is the fundamental cycle of the edge `e` outside the spanning tree `T`:
the cycle in `T` and `e` with coefficient `1` at `e`. The columns of edges in `T` vanish. -/
structure IsFundamental (s t : E → V) (r : V) (T : Finset E) (c : Matrix E E ℤ) : Prop where
  cycle : redInc s t r * c = 0
  off : ∀ f ∉ T, ∀ e, c f e = if f = e then 1 else 0
  tree : ∀ e ∈ T, ∀ f, c f e = 0
  proj : ∃ P, c = 1 - P * redInc s t r
  entry : ∀ f e, c f e = 0 ∨ c f e = 1 ∨ c f e = -1

/-- Every spanning tree has fundamental cycles, with entries `0`, `1` and `-1`. -/
theorem exists_isFundamental (hT : Connects s t T) (hc : #T + 1 = Fintype.card V) (r : V) :
    ∃ c, IsFundamental s t r T c := by
  obtain ⟨P, hP, hP'⟩ := exists_right_inverse hT r
  have hcard : T ∈ univ.powersetCard (Fintype.card {v // v ≠ r}) := by
    have := card_ne_add_one r
    simp only [mem_powersetCard, subset_univ, true_and]
    lia
  let σ := TreeCauchyBinet.numbering hcard
  have hr : Set.range (fun i ↦ (σ i).1) = (T : Set E) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ i).2, fun hx ↦ ⟨σ.symm ⟨x, hx⟩, by simp⟩⟩
  have hi : Function.Injective fun i ↦ (σ i).1 := Subtype.val_injective.comp σ.injective
  have hMN := submatrix_mul_submatrix hi (by rwa [hr]) hP'
  have hdet := isUnit_det (r := r) hi (by rwa [hr])
  have hoff : ∀ f ∉ T, ∀ e, (1 - P * redInc s t r : Matrix E E ℤ) f e = if f = e then 1 else 0 := by
    intro f hf e
    rw [Matrix.sub_apply, Matrix.mul_apply, sum_eq_zero fun v _ ↦ by rw [hP f hf, zero_mul],
      sub_zero, Matrix.one_apply]
  have hsurj {f : E} (hf : f ∈ T) : ∃ i, (σ i).1 = f := ⟨σ.symm ⟨f, hf⟩, by simp⟩
  have htree : ∀ e ∈ T, ∀ f, (1 - P * redInc s t r : Matrix E E ℤ) f e = 0 := by
    intro e he f
    by_cases hf : f ∈ T
    · obtain ⟨i, rfl⟩ := hsurj hf
      obtain ⟨j, rfl⟩ := hsurj he
      have := congrArg (fun A : Matrix _ _ ℤ ↦ A i j) (_root_.mul_eq_one_comm.mp hMN)
      rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply]
      refine (if_congr hi.eq_iff rfl rfl).trans ?_
      rw [← Matrix.one_apply]
      exact this.symm
    · rw [hoff f hf, ite_eq_right fun h : f = e ↦ hf (h ▸ he)]
  refine ⟨1 - P * redInc s t r, ?_, hoff, htree, ⟨P, rfl⟩, fun f e ↦ ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.mul_one, sub_self]
  by_cases hf : f ∈ T
  swap
  · rw [hoff f hf]
    split_ifs <;> simp
  by_cases he : e ∈ T
  · exact Or.inl (htree e he f)
  obtain ⟨i, rfl⟩ := hsurj hf
  set M := (redInc s t r).submatrix id fun i ↦ (σ i).1 with hM
  set N := P.submatrix (fun i ↦ (σ i).1) id with hN
  have hadj : M.adjugate = M.det • N := by
    rw [← Matrix.mul_one M.adjugate, ← hMN, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul]
  have h1 : M.det * (P * redInc s t r) (σ i).1 e =
      ((redInc s t r).submatrix id (Function.update (fun i ↦ (σ i).1) i e)).det := by
    have h2 : (redInc s t r).submatrix id (Function.update (fun i ↦ (σ i).1) i e) =
        M.updateCol i fun v ↦ redInc s t r v e := by
      ext v j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj, hM]
    rw [h2, ← cramer_apply, cramer_eq_adjugate_mulVec, hadj, smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
    rfl
  have h3 := det_mem (s := s) (t := t) (Function.update (fun i ↦ (σ i).1) i e)
  rw [← h1] at h3
  rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_right fun h : (σ i).1 = e ↦ he (h ▸ (σ i).2),
    zero_sub]
  rcases Int.isUnit_iff.mp hdet with h | h <;> rw [h] at h3 <;> lia

namespace IsFundamental

/-- Every cycle, with coefficients in any ring, is the combination of fundamental cycles given by
its values outside the tree. -/
theorem mulVec_eq (h : IsFundamental s t r T c) {R : Type*} [CommRing R] {z : E → R}
    (hz : (redInc s t r).map (Int.cast : ℤ → R) *ᵥ z = 0) :
    c.map (Int.cast : ℤ → R) *ᵥ z = z := by
  obtain ⟨P, rfl⟩ := h.proj
  have h1 : (1 - P * redInc s t r).map (Int.cast : ℤ → R) =
      1 - P.map (Int.cast : ℤ → R) * (redInc s t r).map (Int.cast : ℤ → R) := by
    have := (Int.castRingHom R).mapMatrix.map_sub 1 (P * redInc s t r)
    rw [map_one] at this
    refine this.trans (congrArg _ ?_)
    exact Matrix.map_mul (f := Int.castRingHom R)
  rw [h1, sub_mulVec, one_mulVec, ← mulVec_mulVec, hz, mulVec_zero, sub_zero]

theorem sum_eq_cast (h : IsFundamental s t r T c) {R : Type*} [CommRing R] {z : E → R}
    (hz : (redInc s t r).map (Int.cast : ℤ → R) *ᵥ z = 0) (f : E) :
    z f = ∑ e : {e // e ∉ T}, (c f e : R) * z e := by
  have h1 := congrFun (h.mulVec_eq hz) f
  rw [← h1]
  simp only [mulVec, dotProduct, map_apply]
  rw [← sum_subtype Tᶜ (by simp) fun e ↦ (c f e : R) * z e]
  exact (sum_subset (subset_univ _) fun e _ he ↦ by
    rw [h.tree e (by simpa using he), Int.cast_zero, zero_mul]).symm

theorem sum_eq (h : IsFundamental s t r T c) {z : E → ℤ} (hz : redInc s t r *ᵥ z = 0) (f : E) :
    z f = ∑ e : {e // e ∉ T}, c f e * z e := by
  have hid : (redInc s t r).map (Int.cast : ℤ → ℤ) = redInc s t r := by ext; simp
  exact h.sum_eq_cast (R := ℤ) (by rwa [hid]) f

/-- A cycle on the edges of a spanning tree vanishes. -/
theorem eq_zero (h : IsFundamental s t r T c) {z : E → ℤ} (hz : redInc s t r *ᵥ z = 0)
    (h0 : ∀ e ∉ T, z e = 0) : z = 0 := by
  ext f
  rw [h.sum_eq hz, sum_eq_zero fun e _ ↦ by rw [h0 e e.2, mul_zero], Pi.zero_apply]

end IsFundamental

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem compl_mem_powersetCard {k l : ℕ} (hkl : k + l = Fintype.card E) {S : Finset E}
    (hS : S ∈ univ.powersetCard k) : Sᶜ ∈ univ.powersetCard l := by
  simp only [mem_powersetCard, subset_univ, true_and] at hS ⊢
  rw [card_compl, hS]
  lia

omit [DecidableEq ι] in
/-- Spanning trees counted by their complements. -/
theorem treeCount_eq_sum_compl (h : Orients G s t)
    [DecidablePred (Connects s t)]
    (hι : Fintype.card ι + Fintype.card {v // v ≠ r} = Fintype.card E) :
    (treeCount G : ℤ) = ∑ S ∈ (univ.powersetCard (Fintype.card ι)).attach,
      if Connects s t S.1ᶜ then 1 else 0 := by
  classical
  rw [h.treeCount_eq (card_ne_add_one r), card_filter, Nat.cast_sum,
    sum_attach (univ.powersetCard (Fintype.card ι))
      fun S ↦ if Connects s t Sᶜ then (1 : ℤ) else 0]
  refine sum_nbij' (fun S ↦ Sᶜ) (fun S ↦ Sᶜ)
    (fun S ↦ compl_mem_powersetCard (by rw [add_comm, hι])) (fun S ↦ compl_mem_powersetCard hι)
    (fun S _ ↦ compl_compl S) (fun S _ ↦ compl_compl S) fun S _ ↦ ?_
  rw [compl_compl]
  push_cast
  rfl

/-- The square block of `A` in the columns `S`. -/
def block (A : Matrix ι E ℤ) (S : Finset E) (hS : S ∈ univ.powersetCard (Fintype.card ι)) :
    Matrix ι ι ℤ :=
  A.submatrix id fun i ↦ (TreeCauchyBinet.numbering hS i).1

omit [DecidableEq E] [DecidableEq ι] in
private theorem exists_numbering {S : Finset E} (hS : S ∈ univ.powersetCard (Fintype.card ι))
    {f : E} (hf : f ∈ S) : ∃ i, (TreeCauchyBinet.numbering hS i).1 = f :=
  ⟨(TreeCauchyBinet.numbering hS).symm ⟨f, hf⟩, by simp⟩

omit [DecidableEq ι] in
private theorem card_compl_add_one {S : Finset E} (hS : S ∈ univ.powersetCard (Fintype.card ι))
    (hι : Fintype.card ι + Fintype.card {v // v ≠ r} = Fintype.card E) :
    #Sᶜ + 1 = Fintype.card V := by
  rw [(mem_powersetCard.mp (compl_mem_powersetCard hι hS)).2, card_ne_add_one]

/-- **Independent integral cycles.** As many independent integral cycles as there are edges outside
a spanning tree have Gram determinant at least the number of spanning trees. -/
theorem treeCount_le_det (h : Orients G s t) {A : Matrix ι E ℤ} (hA : redInc s t r * Aᵀ = 0)
    (hind : ∀ u : ι → ℤ, u ᵥ* A = 0 → u = 0)
    (hι : Fintype.card ι + Fintype.card {v // v ≠ r} = Fintype.card E) :
    (treeCount G : ℤ) ≤ (A * Aᵀ).det := by
  classical
  rw [TreeCauchyBinet.det_mul_transpose_eq_sum, treeCount_eq_sum_compl h hι]
  refine sum_le_sum fun S _ ↦ ?_
  split_ifs with hS
  swap
  · exact sq_nonneg _
  change 1 ≤ (block A S.1 S.2).det ^ 2
  suffices (block A S.1 S.2).det ≠ 0 from Int.add_one_le_iff.mpr (sq_pos_of_ne_zero this)
  intro h0
  obtain ⟨u, hu, hu'⟩ := exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨c, hc⟩ := exists_isFundamental hS (card_compl_add_one S.2 hι) r
  refine hu (hind u (hc.eq_zero ?_ fun e he ↦ ?_))
  · rw [← mulVec_transpose, mulVec_mulVec, hA, zero_mulVec]
  · obtain ⟨i, rfl⟩ := exists_numbering S.2 (by simpa using he)
    exact congrFun hu' i

/-- **Fundamental cycles.** The Gram determinant of the fundamental cycles of a spanning tree is
the number of spanning trees. -/
theorem det_fundamental (h : Orients G s t) (hc : IsFundamental s t r T c)
    (e : ι ≃ {e // e ∉ T})
    (hι : Fintype.card ι + Fintype.card {v // v ≠ r} = Fintype.card E) :
    ((c.submatrix id fun i ↦ (e i).1)ᵀ * (c.submatrix id fun i ↦ (e i).1)).det =
      treeCount G := by
  classical
  set A := (c.submatrix id fun i ↦ (e i).1)ᵀ with hA
  rw [← transpose_transpose (c.submatrix id fun i ↦ (e i).1), ← hA,
    TreeCauchyBinet.det_mul_transpose_eq_sum, treeCount_eq_sum_compl h hι]
  refine sum_congr rfl fun S _ ↦ ?_
  change (block A S.1 S.2).det ^ 2 = _
  have hsum {z : E → ℤ} (hz : redInc s t r *ᵥ z = 0) (f : E) :
      z f = ∑ i, A i f * z (e i) := by
    rw [hc.sum_eq hz, ← e.sum_comp]
    rfl
  split_ifs with hS
  · obtain ⟨c', hc'⟩ := exists_isFundamental hS (card_compl_add_one S.2 hι) r
    refine Int.isUnit_sq (IsUnit.of_mul_eq_one
      (c'.submatrix (fun i ↦ (e i).1) fun i ↦ (TreeCauchyBinet.numbering S.2 i).1).det ?_)
    rw [← det_transpose, ← det_mul, ← det_one (n := ι) (R := ℤ)]
    congr 1
    ext i j
    have h1 := hsum (z := fun f ↦ c' f (TreeCauchyBinet.numbering S.2 j).1)
      (funext fun v ↦ congrArg (fun B : Matrix _ _ ℤ ↦ B v _) hc'.cycle)
      (TreeCauchyBinet.numbering S.2 i).1
    rw [hc'.off _ (by simp)] at h1
    rw [Matrix.one_apply]
    refine h1.symm.trans (if_congr ?_ rfl rfl)
    rw [Subtype.val_injective.eq_iff, (TreeCauchyBinet.numbering S.2).injective.eq_iff]
  · rw [sq_eq_zero_iff, ← exists_vecMul_eq_zero_iff]
    have hS' : S.1ᶜ ∈ univ.powersetCard (Fintype.card {v // v ≠ r}) :=
      compl_mem_powersetCard hι S.2
    let σ : {v // v ≠ r} → E := fun v ↦ (TreeCauchyBinet.numbering hS' v).1
    have hσ : σ.Injective :=
      Subtype.val_injective.comp (TreeCauchyBinet.numbering hS').injective
    have hr : Set.range σ = ((S.1ᶜ : Finset E) : Set E) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (TreeCauchyBinet.numbering hS' i).2,
        fun hx ↦ exists_numbering hS' hx⟩
    obtain ⟨w, hw, hw'⟩ := exists_mulVec_eq_zero_iff.mpr
      (det_eq_zero (s := s) (t := t) (σ := σ) (by rwa [hr]))
    let z : E → ℤ := Function.extend σ w 0
    have hzσ (v) : z (σ v) = w v := hσ.extend_apply _ _ _
    have hz0 {f} (hf : f ∉ Set.range σ) : z f = 0 := Function.extend_apply' _ _ _ hf
    have hz : redInc s t r *ᵥ z = 0 := by
      rw [← hw']
      ext v
      exact (Fintype.sum_of_injective σ hσ _ _
        (fun f hf ↦ by rw [hz0 hf, mul_zero]) fun i ↦ by rw [hzσ]; rfl).symm
    refine ⟨fun i ↦ z (e i), fun h0 ↦ hw ?_, ?_⟩
    · ext v
      have h1 := hsum hz (σ v)
      rw [sum_eq_zero fun i _ ↦ by rw [show z (e i) = 0 from congrFun h0 i, mul_zero]] at h1
      rwa [hzσ] at h1
    · ext j
      have h1 := hsum hz (TreeCauchyBinet.numbering S.2 j).1
      rw [show z (TreeCauchyBinet.numbering S.2 j).1 = 0 from
        hz0 fun h' ↦ by
          have : (TreeCauchyBinet.numbering S.2 j).1 ∈ ((S.1ᶜ : Finset E) : Set E) := hr ▸ h'
          simp at this] at h1
      rw [Pi.zero_apply, h1]
      exact sum_congr rfl fun i _ ↦ mul_comm _ _

end Gram

omit [DecidableEq V] [DecidableEq E] in
/-- A connected graph has a spanning tree. -/
theorem exists_connects (h : Orients G s t) (hG : G.Connected) :
    ∃ T : Finset E, Connects s t T ∧ #T + 1 = Fintype.card V := by
  classical
  obtain ⟨T, hT, hT'⟩ := hG.exists_isTree_le
  have h1 := h.edgeGraph_edges hT
  refine ⟨({e | T.Adj (s e) (t e)} : Finset E), (h.isTree_edgeGraph_iff _).mp ?_⟩
  simpa [h1] using hT'

end StatMech.CutCount.TreeCycles
