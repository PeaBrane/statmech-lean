module

public import StatMech.FK.Tiles.TermPool

/-!
# Finitely many candidate terms through the two types of reflection

The pair of assignments actually selected on each torus can vary. The
coefficients and local data of every possible pair come from a single finite
family. In a band the first chosen assignment supplies the common walls.
-/

@[expose] public section
noncomputable section
open Filter Classical
open scoped ComplexConjugate
namespace StatMech.Tiles.PlaneTrace.TermPool
open Diagram

variable {L : ℕ → ℕ} {N Q : ∀ j, Comb (L j)}

/-- Form all pairs of candidates, allowing a repeated candidate. -/
def square (h : TermPool N) (w : ℂ → ℂ → ℂ)
    (f : ∀ j, Diagram (L j) → Diagram (L j) → Diagram (L j))
    (hf : ∀ i k, ∃ F, FixedData (fun j ↦ f j (h.term i j) (h.term k j)) F)
    (hq : ∀ j, Q j = ((N j ×ˢ N j).map fun z ↦ (w z.1.1 z.2.1, f j z.1.2 z.2.2))) :
    TermPool Q where
  ι := h.ι × h.ι
  coeff z := w (h.coeff z.1) (h.coeff z.2)
  term z j := f j (h.term z.1 j) (h.term z.2 j)
  ports z := (hf z.1 z.2).choose
  fixed z := (hf z.1 z.2).choose_spec
  bound := h.bound ^ 2
  size := by
    filter_upwards [h.size] with j hj
    rw [hq, List.length_map, List.length_product, sq]
    exact Nat.mul_le_mul hj hj
  cover := by
    filter_upwards [h.cover] with j hj z hz
    rw [hq] at hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
    obtain ⟨i, rfl⟩ := hj x hx
    obtain ⟨k, rfl⟩ := hj y hy
    exact ⟨(i, k), rfl⟩

variable [∀ j, NeZero (L j)] (h : TermPool N) (hg : Tendsto L atTop atTop)
  (he : ∀ j, Even (L j))

/-- The original half followed by an independently chosen conjugate mirror. -/
def axisLeft (a low : Bool) (c : ℤ) :
    TermPool (fun j ↦ let k := Seam.key (L j) low c
      (N j).join a k ((N j).reflect a k)) := by
  refine h.square (fun x y ↦ x * conj y) (fun j D E ↦
    let k := Seam.key (L j) low c
    Diagram.join a k D (E.reflect a k)) ?_ ?_
  · intro i k
    obtain ⟨_, hr⟩ := (h.fixed k).axisReflect hg he a low c
    exact (h.fixed i).axisJoin hr hg he a low c
  intro j
  let k := Seam.key (L j) low c
  have eq := FixedSum.product_map (N j) (N j) id (fun z ↦ (conj z.1, z.2.reflect a k))
  rw [List.map_id] at eq
  dsimp only
  rw [Comb.join, Comb.reflect, eq, List.map_map]
  rfl

/-- In the other axis child the reflected factor comes first. -/
def axisRight (a low : Bool) (c : ℤ) :
    TermPool (fun j ↦ let k := Seam.key (L j) low c
      ((N j).reflect a k).join a k (N j)) := by
  refine h.square (fun x y ↦ conj x * y) (fun j D E ↦
    let k := Seam.key (L j) low c
    Diagram.join a k (D.reflect a k) E) ?_ ?_
  · intro i k
    obtain ⟨_, hr⟩ := (h.fixed i).axisReflect hg he a low c
    exact hr.axisJoin (h.fixed k) hg he a low c
  intro j
  let k := Seam.key (L j) low c
  have eq := FixedSum.product_map (N j) (N j) (fun z ↦ (conj z.1, z.2.reflect a k)) id
  rw [List.map_id] at eq
  dsimp only
  rw [Comb.join, Comb.reflect, eq, List.map_map]
  rfl

/-- Off-wall tags can be chosen at each volume separately. -/
def bandExterior (p : ∀ j, BoxFrame (L j)) (c : ℤ) (s : Bool)
    (xs : ∀ j, List (FeatureLog (L j)))
    (hs : TermPool (fun j ↦ ((p j).exterior c s).terms)) :
    TermPool (fun j ↦ ((p j).bandSide c s (xs j)).terms) := by
  let t := fun j ↦ FeatureLog.tags (FeatureLog.copies (diagFlag (c : ZMod (L j))) (xs j))
  exact hs.square (fun x y ↦ x * conj y) (fun j D E ↦ bandChild c s D D E (t j))
    (fun i k ↦ (hs.fixed i).diagonal (hs.fixed i) (hs.fixed k) hg he c s t)
    (fun j ↦ FixedSum.band_terms (p j) c s (xs j))

end StatMech.Tiles.PlaneTrace.TermPool
