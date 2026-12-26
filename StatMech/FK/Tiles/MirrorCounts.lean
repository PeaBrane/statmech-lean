module

public import StatMech.FK.Tiles.Totals
import Mathlib.Tactic.FinCases

/-!
# Copies on the two sides of a diagonal extraction

On a square torus the reflection in `y = x + k` reverses the order of the two flags at a
mark, and changes the signs of drops and charges. The two boundaries of the band may have
different offsets. Given intact local patches, no overlaps and no extra features in the two
children, `Mirrored.of_diagonal` and `Mirrored.counts` give the multiplicity identities of
`Inputs.extract_copies`. The construction of the children and the baseline bound are separate.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {lam : ℝ} {D A B : Diagram M}

section Counts

variable [NeZero M]

/-- Each child contains one part of the parent features and the mirror of that part.
Marks are recorded by their two arc weights in order. -/
structure Mirrored (lam : ℝ) (D A B : Diagram M) : Prop where
  points : ∃ s t, D.charges = s + t ∧ A.charges = s + s.map Neg.neg ∧
    B.charges = t + t.map Neg.neg
  banks : ∃ s t, D.marks lam = s + t ∧ A.marks lam = s + s.map Prod.swap ∧
    B.marks lam = t + t.map Prod.swap

private theorem count_copies {α : Type*} [DecidableEq α] {r : α → α}
    (hr : Function.Involutive r) {d a b : Multiset α}
    (h : ∃ s t, d = s + t ∧ a = s + s.map r ∧ b = t + t.map r) (x : α) :
    a.count x + b.count x = d.count x + d.count (r x) ∧ a.count (r x) = a.count x ∧
      b.count (r x) = b.count x := by
  obtain ⟨s, t, rfl, rfl, rfl⟩ := h
  have flip (u : Multiset α) : (u.map r).count x = u.count (r x) := by
    rw [← Multiset.count_map_eq_count' r u hr.injective (r x), hr x]
  simp only [Multiset.count_add, flip, Multiset.count_map_eq_count' r _ hr.injective]
  omega

/-- The point and bank counts in a pair of norm children, including each child's symmetry. -/
theorem Mirrored.counts (h : Mirrored lam D A B) :
    (∀ x, A.pointCount x + B.pointCount x = D.pointCount x + D.pointCount (-x) ∧
      A.pointCount (-x) = A.pointCount x ∧ B.pointCount (-x) = B.pointCount x) ∧
    ∀ w w', A.markCount lam w w' + B.markCount lam w w' =
        D.markCount lam w w' + D.markCount lam w' w ∧
      A.markCount lam w' w = A.markCount lam w w' ∧
      B.markCount lam w' w = B.markCount lam w w' := by
  constructor
  · intro x
    simp only [← count_charges]
    exact count_copies neg_neg h.points x
  · intro w w'
    simp only [← count_marks]
    exact count_copies Prod.swap_swap h.banks (w, w')

end Counts

/-! ### Diagonal reflection on the lattice -/

/-- Reflection in `y = x + k` acts by the same formula on corners and lower left tile indices. -/
def diagCorner (k : ZMod M) (v : Tile M) : Tile M := (v.2 - k, v.1 + k)

/-- The reflected flag. East and north are interchanged, as are west and south. -/
def diagFlag (k : ZMod M) (f : Flag M) : Flag M :=
  (diagCorner k f.1, ![1, 0, 3, 2] f.2)

/-- The flag just before the reflected mark, since the order along the bank reverses. -/
def diagMark (k : ZMod M) (f : Flag M) : Flag M := diagFlag k (along f 1)

variable (k : ZMod M)

theorem diagCorner_involutive : Function.Involutive (diagCorner k) := by
  intro v
  simp [diagCorner]

theorem diagFlag_involutive : Function.Involutive (diagFlag k) := by
  rintro ⟨t, d⟩
  fin_cases d <;> simp [diagFlag, diagCorner]

theorem along_diagMark (f : Flag M) : along (diagMark k f) 1 = diagFlag k f := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [diagMark, diagFlag, diagCorner, along, move, dir] <;> ring

theorem diagMark_involutive : Function.Involutive (diagMark k) := by
  intro f
  rw [diagMark, along_diagMark, diagFlag_involutive k f]

theorem stem_diagMark (f : Flag M) : stem (diagMark k f) = diagFlag k (opp (stem f)) := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [diagMark, diagFlag, diagCorner, stem, along, opp, move, dir] <;> ring

theorem sideAt_diagCorner (v : Tile M) (a : Fin 4) :
    sideAt (diagCorner k v) a = diagFlag k (opp (sideAt v (![1, 0, 3, 2] a))) := by
  obtain ⟨x, y⟩ := v
  fin_cases a <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [diagFlag, diagCorner, sideAt, opp, move, dir] <;> ring

/-! ### Intact features on one side of the removed band -/

/-- Local data of a norm child `E`. The retained corners `V` and banks `F` miss their own
images. Around each of them the relevant sides and strings survive in both copies. No
additional points or marks arise, in particular on the join. -/
structure DiagonalSide (k : ZMod M) (D E : Diagram M) (V : Finset (Tile M))
    (F : Finset (Flag M)) : Prop where
  points_apart : ∀ v ∈ V, diagCorner k v ∉ V
  points_cover : ∀ v, E.Point v → v ∈ V ∨ diagCorner k v ∈ V
  free : ∀ v ∈ V, ∀ u ∈ [v, diagCorner k v], ∀ a,
    E.wall (sideAt u a) = false ∧ E.source (sideAt u a) = none
  strings : ∀ v ∈ V, ∀ a, E.string (sideAt v a) = D.string (sideAt v a) ∧
    E.string (diagFlag k (opp (sideAt v a))) = D.string (opp (sideAt v a))
  marks_apart : ∀ f ∈ F, diagMark k f ∉ F
  marks_cover : ∀ f, E.Mark f → f ∈ F ∨ diagMark k f ∈ F
  banks : ∀ f ∈ F, ∀ g ∈ [f, along f 1], ∀ u ∈ [g, diagFlag k g],
    E.wall u ∧ E.base u = D.base g ∧ E.high u = D.high g
  stems : ∀ f ∈ F, E.string (stem f) = D.string (stem f) ∧
    E.string (diagFlag k (opp (stem f))) = D.string (opp (stem f))

variable {k : ZMod M} {V : Finset (Tile M)} {F : Finset (Flag M)}

/-- A copied corner has the same charge, and its mirror the opposite charge. -/
theorem DiagonalSide.point (h : DiagonalSide k D A V F)
    (ho : ∀ f, D.string (opp f) = -D.string f) {v : Tile M} (hv : v ∈ V) (hp : D.Point v) :
    A.Point v ∧ A.Point (diagCorner k v) ∧ A.charge v = D.charge v ∧
      A.charge (diagCorner k v) = -D.charge v := by
  have e : A.charge v = D.charge v := sum_congr rfl fun a _ ↦ (h.strings v hv a).1
  have e' : A.charge (diagCorner k v) = -D.charge v := by
    simp only [charge, sideAt_diagCorner, fun a ↦ (h.strings v hv a).2, ho, Fin.sum_univ_four]
    simp
    ring
  exact ⟨⟨e ▸ hp.1, h.free v hv v (by simp)⟩,
    ⟨by rw [e', neg_ne_zero]; exact hp.1, h.free v hv _ (by simp)⟩, e, e'⟩

/-- The mirror interchanges the two wall bases and reverses the string on the stem. -/
theorem DiagonalSide.mark (h : DiagonalSide k D A V F)
    (ho : ∀ f, D.string (opp f) = -D.string f) {f : Flag M} (hf : f ∈ F) (hm : D.Mark f) :
    A.Mark f ∧ A.Mark (diagMark k f) ∧ A.drop lam f = D.drop lam f ∧
      A.drop lam (diagMark k f) = -D.drop lam f := by
  obtain ⟨w, b, t⟩ := h.banks f hf f (by simp) f (by simp)
  obtain ⟨w', b', t'⟩ := h.banks f hf (along f 1) (by simp) (along f 1) (by simp)
  obtain ⟨u, c, s⟩ := h.banks f hf f (by simp) (diagFlag k f) (by simp)
  obtain ⟨u', c', s'⟩ := h.banks f hf (along f 1) (by simp) (diagFlag k (along f 1)) (by simp)
  refine ⟨⟨w, w', by rw [t', t, hm.2.2]⟩, ?_, ?_, ?_⟩
  · rw [Mark, along_diagMark, diagMark]
    exact ⟨u', u, by rw [s, s', hm.2.2]⟩
  · rw [drop, drop, b, b', (h.stems f hf).1]
  · rw [drop, drop, stem_diagMark, along_diagMark, diagMark, c', c, (h.stems f hf).2, ho]
    ring

private theorem paired_map {α β : Type*} [Fintype α] {r : α → α} (hr : Function.Involutive r)
    {T : Finset α} {p : α → Prop} [DecidablePred p] (apart : ∀ x ∈ T, r x ∉ T)
    (cover : ∀ x, p x → x ∈ T ∨ r x ∈ T) (f g : α → β) (σ : β → β)
    (copies : ∀ x ∈ T, p x ∧ p (r x) ∧ g x = f x ∧ g (r x) = σ (f x)) :
    (univ.filter p).val.map g = T.val.map f + (T.val.map f).map σ := by
  let e : α ↪ α := ⟨r, hr.injective⟩
  have hd : Disjoint T (T.map e) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨y, hyt, rfl⟩ := mem_map.mp hy
    exact apart y hyt hx
  have he : univ.filter p = T.disjUnion (T.map e) hd := by
    ext x
    rw [mem_filter, mem_disjUnion, mem_map, and_iff_right (mem_univ x)]
    constructor
    · intro hx
      exact (cover x hx).imp_right fun hy ↦ ⟨r x, hy, hr x⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact (copies x hx).1
      · exact (copies y hy).2.1
  rw [he]
  change (T.val + T.val.map r).map g = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun x hx ↦ (copies x hx).2.2.1)
    (Multiset.map_congr rfl fun x hx ↦ (copies x hx).2.2.2)

variable [NeZero M]

private theorem DiagonalSide.charges_eq (h : DiagonalSide k D A V F)
    (ho : ∀ f, D.string (opp f) = -D.string f) (hp : ∀ v ∈ V, D.Point v) :
    A.charges = V.val.map D.charge + (V.val.map D.charge).map Neg.neg :=
  paired_map (diagCorner_involutive k) h.points_apart h.points_cover D.charge A.charge Neg.neg
    fun v hv ↦ h.point ho hv (hp v hv)

private def weights (lam : ℝ) (D : Diagram M) (f : Flag M) : ℝ × ℝ :=
  (arcWeight lam (D.drop lam f), arcWeight lam (-D.drop lam f))

private theorem DiagonalSide.marks_eq (h : DiagonalSide k D A V F)
    (ho : ∀ f, D.string (opp f) = -D.string f) (hm : ∀ f ∈ F, D.Mark f) :
    A.marks lam = F.val.map (weights lam D) + (F.val.map (weights lam D)).map Prod.swap := by
  refine paired_map (diagMark_involutive k) h.marks_apart h.marks_cover (weights lam D)
    (weights lam A) Prod.swap fun f hf ↦ ?_
  obtain ⟨h₁, h₂, e, e'⟩ := h.mark (lam := lam) ho hf (hm f hf)
  exact ⟨h₁, h₂, by simp only [weights, e], by simp only [weights, e', neg_neg, Prod.swap]⟩

/-- Split the actual corners and bank flags by their sides of the band. Each norm child
contains the corresponding intact patches and their reflections in its own diagonal. -/
theorem Mirrored.of_diagonal {k₁ k₂ : ZMod M} (ho : ∀ f, D.string (opp f) = -D.string f)
    (p : Tile M → Prop) (q : Flag M → Prop)
    (hA : DiagonalSide k₁ D A ((univ.filter D.Point).filter p) ((univ.filter D.Mark).filter q))
    (hB : DiagonalSide k₂ D B ((univ.filter D.Point).filter fun v ↦ ¬p v)
      ((univ.filter D.Mark).filter fun f ↦ ¬q f)) : Mirrored lam D A B := by
  constructor
  · refine ⟨_, _, ?_, hA.charges_eq ho ?_, hB.charges_eq ho ?_⟩
    · simp only [charges, filter_val, ← Multiset.map_add, Multiset.filter_add_not]
    · exact fun v hv ↦ (mem_filter.mp (mem_filter.mp hv).1).2
    · exact fun v hv ↦ (mem_filter.mp (mem_filter.mp hv).1).2
  · refine ⟨_, _, ?_, hA.marks_eq ho ?_, hB.marks_eq ho ?_⟩
    · simp only [marks, filter_val, ← Multiset.map_add, Multiset.filter_add_not]
      rfl
    · exact fun f hf ↦ (mem_filter.mp (mem_filter.mp hf).1).2
    · exact fun f hf ↦ (mem_filter.mp (mem_filter.mp hf).1).2

end StatMech.Tiles.Diagram
