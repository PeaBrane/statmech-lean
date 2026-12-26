module

public import StatMech.FK.Tiles.Boxes

/-!
# Axis cuts of stencil boxes

A seam with a margin around each centre separates all its local choices. Splitting
assignments before evaluating the diagrams preserves multiplicities in both halves.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram.Boxes

variable {M : ℕ} {ι : Type}

section
variable (p : Boxes M ι)

private def splitAt (S : ι → Prop) :
    Assignment p.arity ≃ Assignment (p.restrict S).arity ×
      Assignment (p.restrict fun i ↦ ¬S i).arity :=
  Equiv.piEquivPiSubtypeProd S (fun i ↦ Fin (p.arity i + 1))

private theorem splitAt_symm (S : ι → Prop) (x y) (i : ι) :
    (p.splitAt S).symm (x, y) i = if hi : S i then x ⟨i, hi⟩ else y ⟨i, hi⟩ := rfl

private theorem half_center {r : ℕ} {a : Bool} {k : ZMod M} (h : p.Margin r a k)
    {i : ι} {t : Tile M} (ht : Near 2 (p.center i) t) : Half a k t ↔ p.inside a k i := by
  refine half_iff_of_near (fun g hg hn ↦ h i g hg ?_) ht
  obtain ⟨x, y, hx, hy, e⟩ := hn
  exact ⟨x, y, by omega, by omega, e⟩

end

variable [Fintype ι] (p : Boxes M ι)

private def weight (x : Assignment p.arity) : ℂ := ∏ i, p.coeff i (x i)

private theorem norm_weight (x : Assignment p.arity) : ‖p.weight x‖ ≤ 1 := by
  rw [weight, norm_prod]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ p.norm i (x i)

-- Use the same enumeration as in `terms` even when the index type is a subtype.
private def choices : List (Assignment p.arity) := univ.toList

private theorem terms_parts : p.terms = ProductCut.parts p.choices p.weight p.diagram := rfl

private theorem perm_choices {κ τ : Type} [Fintype κ] [Fintype τ] (L : Boxes M κ)
    (R : Boxes M τ) (e : Assignment p.arity ≃ Assignment L.arity × Assignment R.arity) :
    (p.choices.map e).Perm (L.choices ×ˢ R.choices) := by
  unfold choices
  apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective)
    ((nodup_toList _).product (nodup_toList _))).2
  rintro ⟨y, z⟩
  simp only [List.mem_map, List.mem_product, mem_toList, mem_univ, true_and]
  exact iff_true_intro (e.surjective (y, z))

private theorem terms_perm (S : ι → Prop) :
    let L := p.restrict S
    let R := p.restrict fun i ↦ ¬S i
    p.terms.Perm (ProductCut.terms L.choices R.choices L.weight R.weight
      fun x y ↦ p.diagram ((p.splitAt S).symm (x, y))) := by
  intro L R
  let e := p.splitAt S
  refine List.Perm.trans ?_ ((p.perm_choices L R e).map fun q ↦
    (L.weight q.1 * R.weight q.2, p.diagram (e.symm q)))
  rw [terms, List.map_map, choices]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply, e.symm_apply_apply]
  exact Prod.ext (Fintype.prod_subtype_mul_prod_subtype S fun i ↦ p.coeff i (x i)).symm rfl

/-- A clear cut with a margin around each box gives an axis step with the two
restricted families and independent copies of their reflections. -/
theorem split_axis {r : ℕ} {a : Bool} {k : ZMod M} {N : Comb M} (h : p.Margin r a k)
    (hp : N.Perm p.terms) (hc : ∀ q ∈ N, q.2.Clear r a k) :
    let A := (p.restrict (p.inside a k)).terms
    let B := (p.restrict fun i ↦ ¬p.inside a k i).terms
    Axis r N (A.join a k (A.reflect a k)) ((B.reflect a k).join a k B) := by
  let S := p.inside a k
  let L := p.restrict S
  let R := p.restrict fun i ↦ ¬S i
  let D := fun (x : Assignment L.arity) (y : Assignment R.arity) ↦
    p.diagram ((p.splitAt S).symm (x, y))
  have hs : ProductCut.Separated L.choices R.choices a k D := by
    constructor
    · intro x _ y _ y' _ f hf
      refine p.same _ _ f fun i hi ↦ ?_
      have hi' : S i := (p.half_center h hi).mp hf
      simp [splitAt_symm, hi']
      rfl
    · intro y _ x _ x' _ f hf
      refine p.same _ _ f fun i hi ↦ ?_
      have hi' : ¬S i := mt (p.half_center h hi).mpr hf
      simp [splitAt_symm, hi']
      rfl
  have hg : ∀ q ∈ N, ∀ q' ∈ N, q.2.Agree r a k q'.2 := by
    intro q hq q' hq'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hq)
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hq')
    exact p.agree h x y
  have hl : (fun x ↦ D x 0) = L.diagram := rfl
  have hr : D 0 = R.diagram := by
    funext y
    apply congrArg p.diagram
    funext i
    by_cases hi : S i <;> simp [splitAt_symm, extend, hi] <;> rfl
  have cut := ProductCut.axis (i₀ := 0) (j₀ := 0) (hp.trans (p.terms_perm S)) hs
    (by simp [choices]) (by simp [choices]) (fun x _ ↦ L.norm_weight x)
    (fun y _ ↦ R.norm_weight y) hc hg
  change Axis r N (L.terms.join a k (L.terms.reflect a k))
    ((R.terms.reflect a k).join a k R.terms)
  rw [L.terms_parts, R.terms_parts, ProductCut.left_terms, ProductCut.right_terms, ← hl, ← hr]
  exact cut

end StatMech.Tiles.Diagram.Boxes
