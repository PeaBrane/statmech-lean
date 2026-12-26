module

public import StatMech.FK.Tiles.BandCharge
public import StatMech.FK.Tiles.BoxFrame
public import StatMech.FK.Tiles.PlacedBand

/-!
# Independent exterior choices in a diagonal extraction

Keep every box on the chosen side, including boxes whose markers will never be extracted.
The two copies are assigned independently. Their product is again a family of boxes and
uses a single parent for the walls. Both norm children use the same split of the labels.
-/

@[expose] public section
noncomputable section
open Finset Classical
open scoped ComplexConjugate
namespace StatMech.Tiles.Diagram
open FeatureLog

variable {M : ℕ}

namespace Boxes

variable {ι : Type} (q : Boxes M ι)

/-- Original and reflected boxes vary separately. Off-wall tags come from the common list. -/
def bandDouble (k : ZMod M) (s : Bool) (P : Diagram M) (t : Flag M → ℝ) : Boxes M (ι ⊕ ι) where
  arity := Sum.elim q.arity q.arity
  center := Sum.elim q.center (diagCorner k ∘ q.center)
  coeff
    | .inl i => q.coeff i
    | .inr i => fun x ↦ conj (q.coeff i x)
  diagram x := bandChild k s P (q.diagram fun i ↦ x (.inl i)) (q.diagram fun i ↦ x (.inr i)) t
  norm := by
    rintro (i | i) x
    · exact q.norm i x
    · simpa only [Complex.norm_conj] using q.norm i x
  fixed _ _ := ⟨rfl, rfl, rfl⟩
  same x y f h := by
    have u := q.same (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) f fun i hi ↦ h (.inl i) hi
    have v := q.same (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i)) (diagFlag k f) fun i hi ↦ by
      apply h (.inr i)
      change Near 2 (diagCorner k (q.center i)) f.1
      rw [← diagCorner_involutive k f.1]
      obtain ⟨a, b, ha, hb, e⟩ := hi
      refine ⟨b, a, hb, ha, ?_⟩
      change diagCorner k (diagFlag k f).1 = _
      rw [e]
      exact Prod.ext (by simp [diagCorner, move]; ring) (by simp [diagCorner, move]; ring)
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp only [bandChild, retag, copyWalls, bandString, bandSource, u.string, v.string,
        u.source, v.source]

variable [Fintype ι]

/-- Every local assignment occurs once, even when several give the same diagram. -/
def assignments : List (Assignment q.arity) := univ.toList

/-- Coefficient before reflection, using just the factors of this family. -/
def productWeight (x : Assignment q.arity) : ℂ := ∏ i, q.coeff i (x i)

private theorem enumerate_pairs {κ : Type} [Fintype κ] (d : Boxes M κ)
    (e : Assignment d.arity ≃ Assignment q.arity × Assignment q.arity)
    (f : Assignment q.arity → Assignment q.arity → Diagram M)
    (h : ∀ x, (∏ i, d.coeff i (x i), d.diagram x) =
      (q.productWeight (e x).1 * conj (q.productWeight (e x).2), f (e x).1 (e x).2)) :
    d.terms.Perm (ProductCut.terms q.assignments q.assignments q.productWeight
      (fun y ↦ conj (q.productWeight y)) f) := by
  have hp : ((univ : Finset (Assignment d.arity)).toList.map e).Perm
      (q.assignments ×ˢ q.assignments) := by
    unfold assignments
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective)
      ((nodup_toList _).product (nodup_toList _))).mpr
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    exact iff_of_true (List.mem_map.mpr ⟨x, by simp, rfl⟩)
      (List.mem_product.mpr ⟨by simp, by simp⟩)
  refine List.Perm.trans ?_ (hp.map fun z ↦
    (q.productWeight z.1 * conj (q.productWeight z.2), f z.1 z.2))
  rw [terms, List.map_map]
  exact List.Perm.of_eq (List.map_congr_left fun x _ ↦ h x)

theorem bandDouble_terms (k : ZMod M) (s : Bool) (P : Diagram M) (t : Flag M → ℝ) :
    (q.bandDouble k s P t).terms.Perm
      (ProductCut.terms q.assignments q.assignments q.productWeight
        (fun y ↦ conj (q.productWeight y))
        fun x y ↦ bandChild k s P (q.diagram x) (q.diagram y) t) := by
  let e : Assignment (Sum.elim q.arity q.arity) ≃ Assignment q.arity × Assignment q.arity :=
    Equiv.sumPiEquivProdPi (fun i ↦ Fin (Sum.elim q.arity q.arity i + 1))
  refine q.enumerate_pairs (q.bandDouble k s P t) e _ ?_
  intro x
  refine Prod.ext ?_ rfl
  dsimp only [productWeight]
  rw [Fintype.prod_sum_type, map_prod]
  rfl

private theorem assignments_le {κ : Type} [Fintype κ] (d : Boxes M κ)
    (e : Assignment d.arity → Assignment q.arity) (he : Function.Injective e) :
    d.assignments.length ≤ q.terms.length := by
  simp only [assignments, terms, List.length_map, length_toList, card_univ]
  exact Fintype.card_le_of_injective e he

/-- Zero extension injects the restricted choices into the full set of choices. -/
theorem assignments_restrict_le (S : ι → Prop) :
    (q.restrict S).assignments.length ≤ q.terms.length := by
  refine q.assignments_le (q.restrict S) (q.extend S) ?_
  intro x y h
  funext i
  obtain ⟨i, hi⟩ := i
  have hi' := congrFun h i
  simp [extend, hi] at hi'
  exact hi'

end Boxes

namespace BoxFrame

variable (p : BoxFrame M) (k : ZMod M) (s : Bool) (xs : List (FeatureLog M))

/-- Freeze all boxes except those with centers in the open exterior half. -/
def exterior : Boxes M {i // bandHalf k s (p.boxes.center i, 0)} :=
  p.boxes.restrict fun i ↦ bandHalf k s (p.boxes.center i, 0)

/-- The norm child of a diagonal cut, enumerated as a full square of exterior assignments. -/
def bandSide : BoxFrame M :=
  let q := p.exterior k s
  let P := p.boxes.diagram 0
  let t := tags (copies (diagFlag k) xs)
  { ι := _ ⊕ _
    boxes := q.bandDouble k s P t
    terms := ProductCut.terms q.assignments q.assignments q.productWeight
      (fun y ↦ conj (q.productWeight y))
      fun x y ↦ bandChild k s P (q.diagram x) (q.diagram y) t
    perm := (q.bandDouble_terms k s P t).symm }

/-- A product still has a term when there are no exterior boxes. -/
theorem terms_ne_nil : p.terms ≠ [] := by
  have h : (p.boxes.productWeight 0, p.boxes.diagram 0) ∈ p.terms :=
    p.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  exact List.ne_nil_of_mem h

theorem norm_le_one : ∀ a ∈ p.terms, ‖a.1‖ ≤ 1 := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (p.perm.mem_iff.mp ha)
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ p.boxes.norm i (x i)

theorem bandSide_length :
    (p.bandSide k s xs).terms.length = (p.exterior k s).assignments.length ^ 2 := by
  simp only [bandSide, ProductCut.terms, List.length_map, List.length_product, sq]

theorem bandSide_length_le : (p.bandSide k s xs).terms.length ≤ p.terms.length ^ 2 := by
  rw [bandSide_length, p.perm.length_eq]
  exact Nat.pow_le_pow_left (p.boxes.assignments_restrict_le _) _

theorem mem_bandSide {a : ℂ × Diagram M} :
    a ∈ (p.bandSide k s xs).terms ↔ ∃ x y : Assignment (p.exterior k s).arity,
      ((p.exterior k s).productWeight x * conj ((p.exterior k s).productWeight y),
        bandChild k s (p.boxes.diagram 0) ((p.exterior k s).diagram x)
          ((p.exterior k s).diagram y) (tags (copies (diagFlag k) xs))) = a := by
  simp only [bandSide, ProductCut.mem_terms, Boxes.assignments, mem_toList, mem_univ, true_and]

/-- If the upper exterior state is written with conjugated coefficients, transpose
the pair of assignments. This leaves the product unchanged up to enumeration order. -/
theorem bandSide_transpose :
    let q := p.exterior k s
    let b := fun i ↦ conj (q.productWeight i)
    (p.bandSide k s xs).terms.Perm (ProductCut.terms q.assignments q.assignments b
      (fun j ↦ conj (b j)) fun i j ↦ bandChild k s (p.boxes.diagram 0)
        (q.diagram j) (q.diagram i) (tags (copies (diagFlag k) xs))) := by
  intro q b
  have hn : q.assignments.Nodup := nodup_toList _
  have hp : ((q.assignments ×ˢ q.assignments).map Prod.swap).Perm
      (q.assignments ×ˢ q.assignments) := by
    apply (List.perm_ext_iff_of_nodup ((hn.product hn).map Prod.swap_injective)
      (hn.product hn)).mpr
    rintro ⟨i, j⟩
    rw [List.mem_map_swap, List.mem_product, List.mem_product, and_comm]
  refine List.Perm.trans ?_ (hp.map fun z ↦
    (b z.1 * conj (b z.2), bandChild k s (p.boxes.diagram 0)
      (q.diagram z.2) (q.diagram z.1) (tags (copies (diagFlag k) xs))))
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro z _
  refine Prod.ext ?_ rfl
  simp [b, q, mul_comm]

theorem fixed_of_mem {d : ℂ × Diagram M} (hd : d ∈ p.terms) :
    d.2.wall = (p.boxes.diagram 0).wall ∧ d.2.base = (p.boxes.diagram 0).base ∧
    d.2.high = (p.boxes.diagram 0).high := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (p.perm.mem_iff.mp hd)
  exact p.boxes.fixed x 0

theorem exterior_mem (x : Assignment (p.exterior k s).arity) :
    ∃ c, (c, (p.exterior k s).diagram x) ∈ p.terms := by
  let y := p.boxes.extend (fun i ↦ bandHalf k s (p.boxes.center i, 0)) x
  exact ⟨p.boxes.productWeight y, p.perm.mem_iff.mpr (List.mem_map.mpr ⟨y, by simp, rfl⟩)⟩

/-- All parent terms give the same copy of the walls, also after tagging the free flags. -/
theorem bandSide_copy {d a : ℂ × Diagram M} (hd : d ∈ p.terms)
    (ha : a ∈ (p.bandSide k s xs).terms) :
    a.2 = (d.2.copyWalls k (bandHalf k s) a.2).retag (tags (copies (diagFlag k) xs)) := by
  obtain ⟨x, y, rfl⟩ := (p.mem_bandSide k s xs).mp ha
  obtain ⟨hw, hb, hh⟩ := p.fixed_of_mem hd
  simp only [bandChild, copyWalls, retag, hw, hb, hh]
  rfl

/-- Each child uses a subset of two actual parent supports. No extra support is introduced. -/
theorem bandSide_support {R J : ℕ} (h : BoxSupported R J p.terms) :
    BoxSupported R (2 * J) (p.bandSide k s xs).terms := by
  apply h.diagonal (p.bandSide k s xs).terms_ne_nil
  intro a ha
  obtain ⟨x, y, rfl⟩ := (p.mem_bandSide k s xs).mp ha
  obtain ⟨c, hc⟩ := p.exterior_mem k s x
  obtain ⟨d, hd⟩ := p.exterior_mem k s y
  refine ⟨_, hc, _, hd, k, ?_⟩
  intro f hf
  rw [(p.fixed_of_mem hc).1, (p.fixed_of_mem hd).1]
  rcases hf with hw | hs
  · simp only [bandChild, retag, copyWalls] at hw
    split at hw
    · exact .inl (.inl hw)
    split at hw
    · exact .inr (.inl hw)
    contradiction
  simp only [bandChild, retag, copyWalls, bandString] at hs
  split at hs
  · exact .inl (.inr hs)
  exact .inr (.inr hs)

/-- The protected patches agree across all terms of the parent. -/
structure BandParents (r : ℕ) : Prop where
  regular : ∀ d ∈ p.terms, d.2.Regular r
  points : ∀ d ∈ p.terms, ∀ a ∈ p.terms, ∀ v, d.2.Point v → a.2.Point v
  strings : ∀ d ∈ p.terms, ∀ a ∈ p.terms, ∀ f,
    ((∃ v, d.2.Point v ∧ ∃ i, f = sideAt v i) ∨ (∃ g, d.2.Mark g ∧ f = stem g)) →
    a.2.string f = d.2.string f

/-- The two remaining tests for a norm side concern individual pairs of exterior terms.
Flux matching includes the second seam of the torus. -/
structure BandReady (r : ℕ) : Prop where
  flux : ∀ x y, BandFluxMatch k s ((p.exterior k s).diagram x) ((p.exterior k s).diagram y)
  regular : ∀ x y, (bandChild k s (p.boxes.diagram 0) ((p.exterior k s).diagram x)
    ((p.exterior k s).diagram y) (tags (copies (diagFlag k) xs))).Regular r

variable {p k s xs} {r : ℕ}

theorem BandReady.bounds (h : p.BandReady k s xs r) :
    ∀ a ∈ (p.bandSide k s xs).terms, a.2.Regular r ∧ ‖a.1‖ ≤ 1 := by
  intro a ha
  refine ⟨?_, (p.bandSide k s xs).norm_le_one a ha⟩
  obtain ⟨x, y, rfl⟩ := (p.mem_bandSide k s xs).mp ha
  exact h.regular x y

variable [NeZero M]

/-- The two independent assignments supply the two protected copies for every parent term. -/
theorem BandParents.strings_side (h : p.BandParents r) (side : p.BandReady k s xs r)
    (region : WallRegion k (p.boxes.diagram 0) (bandHalf k s))
    {d : ℂ × Diagram M} (hd : d ∈ p.terms) {V : Finset (Tile M)}
    (hm : BandMargins k s d.2 V) (hv : ∀ v, v ∈ V ↔ d.2.Point v ∧ bandHalf k s (v, 0)) :
    ∀ a ∈ (p.bandSide k s xs).terms, BandStrings k d.2 a.2 (bandHalf k s) V := by
  intro a ha
  have hw := congrArg Diagram.wall (p.bandSide_copy k s xs hd ha)
  obtain ⟨x, y, rfl⟩ := (p.mem_bandSide k s xs).mp ha
  obtain ⟨c, hc⟩ := p.exterior_mem k s x
  obtain ⟨b, hb⟩ := p.exterior_mem k s y
  have hr := h.regular d hd
  have he := h.regular _ hb
  have hM : 4 ≤ M := by have := hr.size; have := hr.pos; omega
  have wp : ∀ f, (p.boxes.diagram 0).wall (opp f) = (p.boxes.diagram 0).wall f := by
    rw [← (p.fixed_of_mem hd).1]
    exact hr.wall_opp
  have hj := bandChild_join hM hr.even region wp (p.fixed_of_mem hc).1 (p.fixed_of_mem hb).1
    he.source_opp he.string_opp (side.flux x y) (tags (copies (diagFlag k) xs))
  have mem (a) (ha : a ∈ p.terms) (v) : v ∈ V ↔ a.2.Point v ∧ bandHalf k s (v, 0) :=
    (hv v).trans (and_congr_left fun _ ↦ ⟨h.points _ hd _ ha v, h.points _ ha _ hd v⟩)
  refine hj.bandStrings hM hr.even hm hr.wall_opp hw (mem _ hc) (mem _ hb) ?_
  intro f hf
  have hf' : (∃ v, d.2.Point v ∧ ∃ i, f = sideAt v i) ∨ (∃ g, d.2.Mark g ∧ f = stem g) := by
    rcases hf with ⟨v, hV, i, rfl⟩ | ⟨g, hg, _, rfl⟩
    · exact .inl ⟨v, (hm.points v hV).1, i, rfl⟩
    exact .inr ⟨g, hg, rfl⟩
  exact ⟨h.strings _ hd _ hc f hf',
    (he.string_opp f).trans ((congrArg Neg.neg (h.strings _ hd _ hb f hf')).trans
      (hr.string_opp f).symm)⟩

/-- Place both actual products at the given levels, with one reference wall array and
one partition of the parent labels. The regularity and flux tests are on exterior pairs. -/
def BandParents.placedBand {lo hi : ZMod M} {ys zs : List (FeatureLog M)}
    (h : p.BandParents r) (left : p.BandReady lo true ys r) (right : p.BandReady hi false zs r)
    (gap : ∀ d ∈ p.terms, d.2.WallGap lo hi)
    (pointGap : ∀ d ∈ p.terms, ∀ v, d.2.Point v →
      (bandInterior lo true (v, 0) ∧ ¬bandHalf hi false (v, 0)) ∨
      (bandInterior hi false (v, 0) ∧ ¬bandHalf lo true (v, 0)))
    (labels : ∀ d ∈ p.terms, d.2.Carries (ys ++ zs))
    (sitesL : ∀ x ∈ ys, bandHalf lo true x.site ∧ ¬bandHalf hi false x.site)
    (sitesR : ∀ x ∈ zs, bandHalf hi false x.site ∧ ¬bandHalf lo true x.site) :
    PlacedBand r p.terms (p.bandSide lo true ys).terms (p.bandSide hi false zs).terms := by
  have href : (p.boxes.productWeight 0, p.boxes.diagram 0) ∈ p.terms :=
    p.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  have walls := (gap _ href).copies (p.boxes.diagram 0) (p.boxes.diagram 0)
  refine ⟨lo, hi, (p.bandSide lo true ys).terms_ne_nil, (p.bandSide hi false zs).terms_ne_nil,
    p.terms_ne_nil, ?_, ⟨p.bandSide_length_le _ _ _, p.bandSide_length_le _ _ _⟩,
    fun d hd ↦ (h.regular d hd).string_opp, gap, pointGap, ?_, ?_, ys, zs, labels,
    sitesL, sitesR, fun _ hd _ ha ↦ p.bandSide_copy lo true ys hd ha,
    fun _ hd _ ha ↦ p.bandSide_copy hi false zs hd ha⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (left.bounds a) (right.bounds a)
  · intro d hd
    exact h.strings_side left walls.left.toWallRegion hd
      ((gap d hd).bandMargins (pointGap d hd)).1 (by simp)
  intro d hd
  refine h.strings_side right walls.right.toWallRegion hd
    ((gap d hd).bandMargins (pointGap d hd)).2 ?_
  rw [upper_points_eq (pointGap d hd)]
  simp

end BoxFrame
end StatMech.Tiles.Diagram
