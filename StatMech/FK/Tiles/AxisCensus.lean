module

public import StatMech.FK.Tiles.BandProduct
public import StatMech.FK.Tiles.SlitPartition
public import StatMech.FK.Tiles.SlitSeparation
public import StatMech.FK.Tiles.SlitSides

/-!
# The slit census of both axis products

One parent summand determines all the slit labels. The cut selects each slit by its
origin, including the two tip tags and the fragment tag. Every mixed term in the norm
square has the same separated family of direct and reflected intervals.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram
open FeatureCopy FeatureLog WallInterval

variable {M r : ℕ} {a : Bool} {k : ZMod M} {S : Finset (WallInterval M)}
  {L : WallInterval M → SlitCopy M} {N A B C : Comb M} {p : ℂ × Diagram M}
  {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} {xs : List (FeatureLog M)}

/-- Test a feature by its tag site, with `true` selecting the half starting at `k`. -/
def FeatureLog.axisTest (a : Bool) (k : ZMod M) (side : Bool) (x : FeatureLog M) : Bool :=
  if side then decide (Half a k x.site.1) else !decide (Half a k x.site.1)

/-- The physical intervals in the product, with the orientation of each mirror restored. -/
def WallInterval.axisCopies (S : Finset (WallInterval M)) (a : Bool) (k : ZMod M)
    (side : Bool) : Finset (WallInterval M) :=
  let R := retained S a k side
  R ∪ R.image (·.reflected (mirror a k))

variable [NeZero M]

/-- In one mixed term the two diagrams need only share the reference wall. Using the
actual doubled lists, both tips and the fragment of each slit inherit one common label. -/
theorem CopyRecord.Census.axisChild {D U V W : Diagram M} {ys : List (FeatureLog M)}
    {z : CopyRecord E D G T F xs} {w : CopyRecord E W G T F ys} (h : z.Census r S L)
    (he : Even M) (hc : D.Clear r a k) (side : Bool) (hu : U.wall = D.wall) (hv : V.wall = D.wall)
    (eq : W = if side then join a k U (V.reflect a k) else join a k (V.reflect a k) U)
    (wt : w.tips = doubled (opp ∘ mirror a k) (mirror a k)
      (z.tips.filter fun x ↦ axisTest a k side x.tag))
    (wf : w.fragments = doubled (opp ∘ mirror a k) (mirror a k)
      (z.fragments.filter fun x ↦ axisTest a k side x.tag)) :
    w.Census r (axisCopies S a k side) (SlitCopy.child (retained S a k side) (mirror a k) L) := by
  have hR : retained S a k side ⊆ S := filter_subset _ _
  have hd := h.separated.double_axis h.wall hR he hc side (by
    intro f hf
    have e := ((wall_retained h.separated h.wall hc side f).mp hf).2
    cases side <;> simpa using e)
  refine h.child (test := axisTest a k side) (.axis a k) hR hd.injective.injOn hd.disjoint
    ?_ ?_ hd.separated ?_ wt wf
  · intro s hs b
    simp only [axisTest, retained, mem_filter, hs, true_and, keep_tipCopy h.separated h.wall hc hs]
  · intro s hs
    simp only [axisTest, retained, mem_filter, hs, true_and,
      keep_fragmentCopy h.separated h.wall hc hs]
  refine Eq.trans ?_ (axis_child_wall h.separated h.wall hc he rfl side)
  rw [eq]
  cases side <;> simp [join, reflect, hu, hv]

namespace SharedCopies

variable {z : SharedCopies E G T F N xs} {hp : p ∈ N}

/-- The common lists are exactly the filtered lists followed by their images. The
same transferred labels enumerate the physical wall of every summand of the product. -/
def AxisCensus (z : SharedCopies E G T F N xs) (r : ℕ) (S : Finset (WallInterval M))
    (L : WallInterval M → SlitCopy M) (a : Bool) (k : ZMod M) (side : Bool) (C : Comb M) : Prop :=
  let test := axisTest a k side
  let m := mirror a k
  (∀ q ∈ C, q.2.Regular r) ∧
  ∃ w : SharedCopies E G T F C (copies m (xs.filter test)),
    w.points = doubled (mirrorCorner a k) m (z.points.filter fun x ↦ test x.tag) ∧
    w.tips = doubled (opp ∘ m) m (z.tips.filter fun x ↦ test x.tag) ∧
    w.fragments = doubled (opp ∘ m) m (z.fragments.filter fun x ↦ test x.tag) ∧
    ∀ q, ∀ hq : q ∈ C, (w.record q hq).Census r (axisCopies S a k side)
      (SlitCopy.child (retained S a k side) m L)

private theorem with_census (side : Bool) (h : (z.record p hp).Census r S L)
    (he : Even M) (hc : p.2.Clear r a k) (hC : z.AxisChild r a k (axisTest a k side) C)
    (rep : ∀ q ∈ C, ∃ U V : Diagram M, U.wall = p.2.wall ∧ V.wall = p.2.wall ∧
      q.2 = if side then join a k U (V.reflect a k) else join a k (V.reflect a k) U) :
    z.AxisCensus r S L a k side C := by
  obtain ⟨hr, w, wp, wt, wf⟩ := hC
  refine ⟨hr, w, wp, wt, wf, fun q hq ↦ ?_⟩
  obtain ⟨U, V, hu, hv, eq⟩ := rep q hq
  exact h.axisChild he hc side hu hv eq wt wf

/-- A single census at the parent of a scheme cut suffices for both products. Agreement
within each factor identifies the wall even for independent choices of its two copies. -/
theorem axis_census (h : (z.record p hp).Census r S L) (hN : N.Perm (A.join a k B))
    (hr : ∀ q ∈ N, q.2.Regular r) (hc : ∀ q ∈ N, q.2.Clear r a k)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x.2.Agree r a k y.2)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x.2.Agree r a k y.2) :
    z.AxisCensus r S L a k true (A.join a k (A.reflect a k)) ∧
    z.AxisCensus r S L a k false ((B.reflect a k).join a k B) := by
  have he := (hr p hp).even
  obtain ⟨hl, hu⟩ := z.axis hN hr hc hA hB
  obtain ⟨i, hi, j, hj, ep⟩ := mem_join_iff.mp (hN.mem_iff.mp hp)
  have e : p.2 = join a k i.2 j.2 := congrArg Prod.snd ep
  constructor
  · refine with_census true h he (hc p hp) hl ?_
    intro q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_join_iff.mp hq
    obtain ⟨u, hu, rfl⟩ := mem_reflect_iff.mp hy
    rw [e]
    refine ⟨_, _, ((hA x hx i hi).join_left j.2).1, ((hA u hu i hi).join_left j.2).1, ?_⟩
    rw [ite_eq_left rfl, join_join_left, (join_reflect_congr he _ _ _).1]
  refine with_census false h he (hc p hp) hu ?_
  intro q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_join_iff.mp hq
  obtain ⟨u, hu, rfl⟩ := mem_reflect_iff.mp hx
  rw [e]
  refine ⟨_, _, ((hB y hy j hj).join_right i.2).1, ((hB u hu j hj).join_right i.2).1, ?_⟩
  rw [ite_eq_right (by decide : ¬(false = true)), join_join_right,
    (join_reflect_congr he _ _ _).2]

end SharedCopies

omit [NeZero M] in
/-- Factor at the specified seam. Keeping the axis and coordinate explicit identifies
the geometric half used to filter the slit and tag lists. -/
theorem Boxes.axis_perm {ι : Type} [Fintype ι] (q : Boxes M ι) (h : q.Margin r a k) :
    let X := q.restrict (q.inside a k)
    let Y := q.restrict fun i ↦ ¬q.inside a k i
    q.terms.Perm (X.terms.join a k Y.terms) := by
  intro X Y
  let P := q.inside a k
  let e : Assignment q.arity ≃ Assignment X.arity × Assignment Y.arity :=
    Equiv.piEquivPiSubtypeProd P (fun i ↦ Fin (q.arity i + 1))
  let D (x y) := q.diagram (e.symm (x, y))
  have split (x y i) : e.symm (x, y) i = if hi : P i then x ⟨i, hi⟩ else y ⟨i, hi⟩ := rfl
  have half {t : Tile M} {i : ι} (ht : Near 2 (q.center i) t) : Half a k t ↔ P i := by
    refine half_iff_of_near (fun g hg hn ↦ h i g hg ?_) ht
    obtain ⟨u, v, hu, hv, eq⟩ := hn
    exact ⟨u, v, by omega, by omega, eq⟩
  have hs : ProductCut.Separated X.assignments Y.assignments a k D := by
    constructor
    · intro x _ y _ y' _ f hf
      apply q.same
      intro i hi
      simp [split, (half hi).mp hf]
      rfl
    intro y _ x _ x' _ f hf
    apply q.same
    intro i hi
    simp [split, mt (half hi).mpr hf]
    rfl
  have hY : D 0 = Y.diagram := by
    funext y
    apply congrArg q.diagram
    funext i
    by_cases hi : P i <;> simp [split, extend, hi, P] <;> rfl
  have pairs : (q.assignments.map e).Perm (X.assignments ×ˢ Y.assignments) := by
    unfold assignments
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective)
      ((nodup_toList _).product (nodup_toList _))).mpr
    rintro ⟨x, y⟩
    simp only [List.mem_map, List.mem_product, mem_toList, mem_univ, true_and]
    exact iff_true_intro (e.surjective (x, y))
  have factor := hs.factor (i₀ := 0) (j₀ := 0) (by simp [assignments]) (by simp [assignments])
    X.productWeight Y.productWeight
  rw [hY] at factor
  refine List.Perm.trans ?_ (List.Perm.of_eq factor)
  refine List.Perm.trans ?_ (pairs.map fun z ↦
    (X.productWeight z.1 * Y.productWeight z.2, D z.1 z.2))
  rw [terms, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, D, Prod.mk.eta, Equiv.symm_apply_apply]
  exact Prod.ext (Fintype.prod_subtype_mul_prod_subtype P fun i ↦ q.coeff i (x i)).symm rfl

/-- Both actual children inherit the census at the same scale. The first child
retains the chosen half and the second its complement. No decomposition of the
parent combination or additional identifications of its walls are required. -/
theorem BoxFrame.Clear.axis_census {b : BoxFrame M} {s : BoxFrame.Seam M}
    (hc : b.Clear r s) {z : SharedCopies E G T F b.terms xs} {hp : p ∈ b.terms}
    (h : (z.record p hp).Census r S L) (hr : ∀ q ∈ b.terms, q.2.Regular r) :
    z.AxisCensus r S L s.1 s.2 true (b.child s false).terms ∧
    z.AxisCensus r S L s.1 s.2 false (b.child s true).terms := by
  refine SharedCopies.axis_census h (b.perm.trans (b.boxes.axis_perm hc.1)) hr hc.2 ?_ ?_
  all_goals
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact b.boxes.agree hc.1 _ _

end StatMech.Tiles.Diagram
