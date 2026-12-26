module

public import StatMech.FK.Tiles.FixedRoot
public import StatMech.FK.Tiles.FixedAxis
public import StatMech.FK.Tiles.FixedBand
public import StatMech.FK.Tiles.BandProduct
import Mathlib.Data.List.Perm.Basic

/-!
# Fixed sums for reflected products

At fixed mesh, enumerate the choices on the retained side once. The two factors of a
norm use independent copies of that enumeration. Reindex the pairs before evaluating
them, so equal terms retain their multiplicities. In a diagonal child the first
exterior term can supply the common wall data.
-/

@[expose] public section
noncomputable section
open Filter Finset Classical
open scoped ComplexConjugate
namespace StatMech.Tiles.PlaneTrace.FixedSum
open Diagram

variable {L : ℕ → ℕ} {N Q : ∀ j, Comb (L j)}

/-- Enumerate the exterior assignments by one finite type. Only the tail of the sequence
needs to have the stated weights and a bijective enumeration. -/
def ofBoxes {ι : Type*} [Fintype ι] {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (q : ∀ j, Boxes (L j) (κ j)) (e : ∀ j, ι → Assignment (q j).arity) (w : ι → ℂ)
    (he : ∀ᶠ j in atTop, Function.Bijective (e j) ∧ ∀ i, (q j).productWeight (e j i) = w i)
    (hf : ∀ i, ∃ F, FixedData (fun j ↦ (q j).diagram (e j i)) F) :
    FixedSum (fun j ↦ (q j).terms) := by
  refine ofFintype w (fun i j ↦ (q j).diagram (e j i)) (fun i ↦ (hf i).choose)
    (fun i ↦ (hf i).choose_spec) ?_
  filter_upwards [he] with j hj
  have h : (q j).assignments.Perm (univ.toList.map (e j)) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).map hj.1.1)).mpr
    intro x
    obtain ⟨i, rfl⟩ := hj.1.2 x
    exact iff_of_true (mem_toList.mpr (mem_univ _)) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  refine (h.map fun x ↦ ((q j).productWeight x, (q j).diagram x)).trans ?_
  rw [List.map_map]
  exact List.Perm.of_eq (List.map_congr_left fun i _ ↦ Prod.ext (hj.2 i) rfl)

theorem product_map {α β γ : Type*} (xs ys : List α) (f : α → β) (g : α → γ) :
    (xs.map f ×ˢ ys.map g) = (xs ×ˢ ys).map (fun z ↦ (f z.1, g z.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.product_cons, List.map_append, List.map_map, ih,
      Function.comp_def]

/-- Form a product with two independent choices and fixed data for each pair. -/
def square (h : FixedSum N) (w : ℂ → ℂ → ℂ)
    (f : ∀ j, Diagram (L j) → Diagram (L j) → Diagram (L j))
    (hf : ∀ i k, ∃ F, FixedData (fun j ↦ f j (h.term i j) (h.term k j)) F)
    (hq : ∀ j, (Q j).Perm ((N j ×ˢ N j).map fun z ↦ (w z.1.1 z.2.1, f j z.1.2 z.2.2))) :
    FixedSum Q := by
  refine ofFintype (fun z : Fin h.size × Fin h.size ↦ w (h.coeff z.1) (h.coeff z.2))
    (fun z j ↦ f j (h.term z.1 j) (h.term z.2 j)) (fun z ↦ (hf z.1 z.2).choose)
    (fun z ↦ (hf z.1 z.2).choose_spec) ?_
  let xs := List.ofFn (id : Fin h.size → Fin h.size)
  have nd : xs.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have perm : (xs ×ˢ xs).Perm univ.toList := by
    apply (List.perm_ext_iff_of_nodup (nd.product nd) (nodup_toList _)).mpr
    simp [List.mem_product, xs, List.mem_ofFn]
  filter_upwards [h.terms] with j hj
  let eval := fun i ↦ (h.coeff i, h.term i j)
  have e : (N j).Perm (xs.map eval) := by
    rw [show xs = List.ofFn id from rfl, List.map_ofFn]
    exact hj
  have pp : (N j ×ˢ N j).Perm (xs.map eval ×ˢ xs.map eval) := e.product e
  refine (hq j).trans ((pp.map _).trans ?_)
  rw [product_map, List.map_map]
  exact perm.map (fun z ↦ (w (h.coeff z.1) (h.coeff z.2), f j (h.term z.1 j) (h.term z.2 j)))

variable [∀ j, NeZero (L j)] (h : FixedSum N) (hg : Tendsto L atTop atTop)
  (he : ∀ j, Even (L j))

/-- The original half followed by an independently chosen conjugate mirror. -/
def axisLeft (a low : Bool) (c : ℤ) :
    FixedSum (fun j ↦ let k := Seam.key (L j) low c
      (N j).join a k ((N j).reflect a k)) := by
  refine h.square (fun x y ↦ x * conj y) (fun j D E ↦
    let k := Seam.key (L j) low c
    Diagram.join a k D (E.reflect a k)) ?_ ?_
  · intro i k
    obtain ⟨_, hr⟩ := (h.fixed k).axisReflect hg he a low c
    exact (h.fixed i).axisJoin hr hg he a low c
  intro j
  let k := Seam.key (L j) low c
  have eq := product_map (N j) (N j) id (fun z ↦ (conj z.1, z.2.reflect a k))
  rw [List.map_id] at eq
  apply List.Perm.of_eq
  dsimp only
  rw [Comb.join, Comb.reflect, eq, List.map_map]
  rfl

/-- In the other axis child the reflected factor comes first. -/
def axisRight (a low : Bool) (c : ℤ) :
    FixedSum (fun j ↦ let k := Seam.key (L j) low c
      ((N j).reflect a k).join a k (N j)) := by
  refine h.square (fun x y ↦ conj x * y) (fun j D E ↦
    let k := Seam.key (L j) low c
    Diagram.join a k (D.reflect a k) E) ?_ ?_
  · intro i k
    obtain ⟨_, hr⟩ := (h.fixed i).axisReflect hg he a low c
    exact hr.axisJoin (h.fixed k) hg he a low c
  intro j
  let k := Seam.key (L j) low c
  have eq := product_map (N j) (N j) (fun z ↦ (conj z.1, z.2.reflect a k)) id
  rw [List.map_id] at eq
  apply List.Perm.of_eq
  dsimp only
  rw [Comb.join, Comb.reflect, eq, List.map_map]
  rfl

/-- Either actual axis child has a fixed sum once the retained boxes do. -/
def axisChild (p : ∀ j, BoxFrame (L j)) (a low : Bool) (c : ℤ) (right : Bool)
    (hs : FixedSum (fun j ↦
      let q := (p j).boxes
      let S := q.inside a (Seam.key (L j) low c)
      (q.restrict fun i ↦ if right then ¬ S i else S i).terms)) :
    FixedSum (fun j ↦ ((p j).child (a, Seam.key (L j) low c) right).terms) := by
  cases right
  · exact hs.axisLeft hg he a low c
  · exact hs.axisRight hg he a low c

/-- An arbitrary family of exterior boxes, doubled with a separate fixed wall diagram.
The assignments in the two copies vary independently, including for empty families. -/
def bandDouble {κ : ℕ → Type} [∀ j, Fintype (κ j)] (q : ∀ j, Boxes (L j) (κ j))
    (hs : FixedSum (fun j ↦ (q j).terms)) {P : ∀ j, Diagram (L j)} {F : Finset Port}
    (hp : FixedData P F) (c : ℤ) (s : Bool) (t : ∀ j, Flag (L j) → ℝ) :
    FixedSum (fun j ↦ ((q j).bandDouble c s (P j) (t j)).terms) := by
  refine hs.square (fun x y ↦ x * conj y) (fun j D E ↦ bandChild c s (P j) D E (t j))
    (fun i k ↦ hp.diagonal (hs.fixed i) (hs.fixed k) hg he c s t) ?_
  intro j
  refine ((q j).bandDouble_terms c s (P j) (t j)).trans (List.Perm.of_eq ?_)
  rw [Boxes.terms, product_map, List.map_map]
  rfl

/-- Any exterior choice gives the same reference wall as the all-zero choice. -/
theorem band_terms {M : ℕ} (p : BoxFrame M) (k : ZMod M) (s : Bool)
    (xs : List (FeatureLog M)) :
    let q := p.exterior k s
    let t := FeatureLog.tags (FeatureLog.copies (diagFlag k) xs)
    (p.bandSide k s xs).terms = (q.terms ×ˢ q.terms).map fun z ↦
      (z.1.1 * conj z.2.1, bandChild k s z.1.2 z.1.2 z.2.2 t) := by
  intro q t
  let eval := fun x ↦ (q.productWeight x, q.diagram x)
  change ProductCut.terms q.assignments q.assignments q.productWeight
    (fun x ↦ conj (q.productWeight x))
    (fun x y ↦ bandChild k s (p.boxes.diagram 0) (q.diagram x) (q.diagram y) t) =
      (q.assignments.map eval ×ˢ q.assignments.map eval).map _
  rw [ProductCut.terms, product_map, List.map_map]
  apply List.map_congr_left
  intro z _
  obtain ⟨hw, hb, hh⟩ := p.boxes.fixed
    (p.boxes.extend (fun i ↦ bandHalf k s (p.boxes.center i, 0)) z.1) 0
  refine Prod.ext rfl ?_
  simp only [Function.comp_def, eval, q, BoxFrame.exterior, Boxes.restrict, bandChild,
    copyWalls, retag, hw, hb, hh]
  rfl

/-- The full diagonal norm product uses only the fixed sum of the exterior choices.
The common reference walls come from those choices and the tags may vary freely. -/
def bandSide (p : ∀ j, BoxFrame (L j)) (c : ℤ) (s : Bool)
    (xs : ∀ j, List (FeatureLog (L j)))
    (hs : FixedSum (fun j ↦ ((p j).exterior c s).terms)) :
    FixedSum (fun j ↦ ((p j).bandSide c s (xs j)).terms) := by
  let t := fun j ↦ FeatureLog.tags (FeatureLog.copies (diagFlag (c : ZMod (L j))) (xs j))
  exact hs.square (fun x y ↦ x * conj y) (fun j D E ↦ bandChild c s D D E (t j))
    (fun i k ↦ (hs.fixed i).diagonal (hs.fixed i) (hs.fixed k) hg he c s t)
    (fun j ↦ List.Perm.of_eq (band_terms (p j) c s (xs j)))

end StatMech.Tiles.PlaneTrace.FixedSum
