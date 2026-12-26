module

public import StatMech.FK.Tiles.Boxes

/-!
# Independent choices in the mirror of a family of boxes

Each retained box and its mirror have independent assignments. Their product enumerates
the terms of the reflected join with multiplicity, including repeated diagrams.
-/

@[expose] public section
noncomputable section
open Finset Classical

namespace StatMech.Tiles.Diagram.Boxes

variable {M : ℕ} {ι : Type} (p : Boxes M ι)

/-- Keep the original on the chosen side (inside the half when `keep` is true) and
join it to an independently chosen, conjugated mirror on the opposite side. -/
def double (keep a : Bool) (k : ZMod M) : Boxes M (ι ⊕ ι) where
  arity := Sum.elim p.arity p.arity
  center := Sum.elim p.center (mirrorTile a k ∘ p.center)
  coeff
    | .inl i => p.coeff i
    | .inr i => fun x ↦ starRingEnd ℂ (p.coeff i x)
  diagram x :=
    let X := p.diagram fun i ↦ x (.inl i)
    let Y := (p.diagram fun i ↦ x (.inr i)).reflect a k
    if keep then join a k X Y else join a k Y X
  norm := by
    rintro (i | i) x
    · exact p.norm i x
    · simpa only [Complex.norm_conj] using p.norm i x
  fixed x y := by
    obtain ⟨w, b, c⟩ := p.fixed (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i))
    obtain ⟨w', b', c'⟩ := p.fixed (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i))
    cases keep <;> simp [join, reflect, w, b, c, w', b', c']
  same x y f h := by
    have u := p.same (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) f fun i hi ↦ h (.inl i) hi
    have v := p.same (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i)) (mirror a k f) fun i hi ↦ by
      apply h (.inr i)
      change Near 2 (mirrorTile a k (p.center i)) f.1
      rw [mirror_eq] at hi
      simpa only [mirrorTile_mirrorTile] using near_mirrorTile a k hi
    cases keep <;> constructor <;>
      simp [join, reflect, u.wall, u.base, u.high, u.string, u.source,
        v.wall, v.base, v.high, v.string, v.source]

private theorem perm_pairs [Fintype ι] {κ : Type} [Fintype κ] (q : Boxes M κ)
    (e : Assignment q.arity ≃ Assignment p.arity × Assignment p.arity)
    (a b : Assignment p.arity → ℂ) (D : Assignment p.arity → Assignment p.arity → Diagram M)
    (h : ∀ x, (∏ i, q.coeff i (x i), q.diagram x) = (a (e x).1 * b (e x).2, D (e x).1 (e x).2)) :
    q.terms.Perm (ProductCut.terms (univ : Finset (Assignment p.arity)).toList
      (univ : Finset (Assignment p.arity)).toList a b D) := by
  let xs := (univ : Finset (Assignment p.arity)).toList
  have hp : ((univ : Finset (Assignment q.arity)).toList.map e).Perm (xs ×ˢ xs) := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective)
      ((nodup_toList _).product (nodup_toList _))).mpr
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact iff_of_true (List.mem_map.mpr ⟨x, by simp, rfl⟩)
      (List.mem_product.mpr ⟨by simp, by simp⟩)
  refine List.Perm.trans ?_ (hp.map fun z ↦ (a z.1 * b z.2, D z.1 z.2))
  rw [List.map_map, terms]
  exact List.Perm.of_eq (List.map_congr_left fun x _ ↦ h x)

/-- The assignment product of the doubled family is the corresponding child of a cut,
up to the order of enumeration. The reflected assignments occur first in the right child. -/
theorem double_terms [Fintype ι] (keep a : Bool) (k : ZMod M) :
    (p.double keep a k).terms.Perm
      (if keep then p.terms.join a k (p.terms.reflect a k)
       else (p.terms.reflect a k).join a k p.terms) := by
  let e : Assignment (Sum.elim p.arity p.arity) ≃ Assignment p.arity × Assignment p.arity :=
    Equiv.sumPiEquivProdPi (fun i ↦ Fin (Sum.elim p.arity p.arity i + 1))
  let xs := (univ : Finset (Assignment p.arity)).toList
  let w (x : Assignment p.arity) := ∏ i, p.coeff i (x i)
  rw [show p.terms = ProductCut.parts xs w p.diagram from rfl]
  cases keep
  · rw [ite_eq_right (by decide), ProductCut.right_terms]
    refine p.perm_pairs (p.double false a k) (e.trans (Equiv.prodComm _ _)) _ _ _ ?_
    intro x
    refine Prod.ext ?_ rfl
    dsimp only [w]
    rw [Fintype.prod_sum_type, mul_comm, map_prod]
    rfl
  · rw [ite_eq_left rfl, ProductCut.left_terms]
    refine p.perm_pairs (p.double true a k) e _ _ _ ?_
    intro x
    refine Prod.ext ?_ rfl
    dsimp only [w]
    rw [Fintype.prod_sum_type, map_prod]
    rfl

end StatMech.Tiles.Diagram.Boxes
