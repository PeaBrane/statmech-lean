module

public import StatMech.FK.Tiles.EpochRows
public import StatMech.FK.Tiles.ReadoutSchedule
public import StatMech.FK.Tiles.TreePivots
public import StatMech.FK.Tiles.AxisCensusTree
public import StatMech.FK.Tiles.BandCensusTree

/-!
# Physical norm products with the original slit prices

The axis inventory determines the log at every seed. Each diagonal cut
reads its own row of the common table and splits that very log. Thus the
physical band tests and the census hold for the same lists of terms.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.BoxFrame Diagram.FeatureLog Diagram.Inventory Diagram.Inventory.Projected

variable {J α : Type} {h d M r e : ℕ} (S : Schedule J α h d)
  (B : BoxFrame M) (x : J → ℤ) (a : AxisInventory M)

/-- Axis instructions in the order in which the cuts are made. -/
def route (x : J → ℤ) (b : Base J α h) : List (BoxFrame.Seam M × Bool) :=
  axisCuts M x b.1.val

variable (n : ℕ)

/-- Start with the actual axis inventory, then keep and double the selected occurrences. -/
def records (b : Base J α h) : (ys : List Bool) → ys.length ≤ d → List (FeatureLog M)
  | [], _ => (a.follow (route x b)).logs
  | s :: ys, len =>
    let hy := Nat.le_of_succ_le len
    let p : Address J α h d := (b, ⟨ys, hy⟩)
    copies (diagFlag (S.levels n (p,s))) (S.selected n p s (records b ys hy))

/-- The list supplied to the product, before taking the mirrored copy. -/
def part : Logs J α h M := fun b ys s ↦
  if hy : ys.length ≤ d then
    S.selected n (b, ⟨ys, hy⟩) s (S.records x a n b ys hy)
  else []

/-- The physical diagram at an address. -/
def frame (p : Address J α h d) : BoxFrame M :=
  rowFrame B x (S.levels n) (S.part x a n) p.1 p.2.val p.2.property

/-- Every occurrence carries its original price, even when it is zero. -/
def labels (p : Address J α h d) : List (FeatureLog M) :=
  S.records x a n p.1 p.2.val p.2.property

theorem frame_entry (b : Base J α h) :
    S.frame B x a n (entry b) = B.follow (route x b) :=
  trunk_follow B x _

theorem products : S.Products n (S.frame B x a n) (S.labels x a n) := by
  intro p c active s k ys
  obtain ⟨base, sides⟩ := S.cons_next active s
  have len := (S.family.child p s).2.property
  rw [sides] at len
  rw [show S.family.child p s = (p.1, ⟨s :: p.2.val, len⟩) from
    Prod.ext base (Subtype.ext sides)]
  constructor
  · change (S.frame B x a n p).bandSide (S.levels n (p, s)) s
      (S.part x a n p.1 p.2.val s) = _
    rw [part, dite_eq_left p.2.property]
    rfl
  · rfl

theorem frame_growth {p : Address J α h d} {c : Bool} (act : S.family.Active p c)
    {R j : ℕ} (supp : BoxSupported R j (S.frame B x a n p).terms) (s : Bool) :
    BoxSupported R (2 * j) (S.frame B x a n (S.family.child p s)).terms := by
  rw [((S.products B x a n) act s).1]
  exact BoxFrame.bandSide_support _ _ _ _ supp

variable {S B x a n} [NeZero M] {p : Address J α h d} {U : Projected}

/-- All the diagonal tests are made at the end of the axis instructions. -/
def Entries (S : Schedule J α h d) (B : BoxFrame M) (x : J → ℤ)
    (a : AxisInventory M) (n r : ℕ) : Prop :=
  ∀ b V, S.family.AxisReach (entry b) → S.initial b = some V →
    Ready (B.follow (route x b)) V n r d (bandRows n S.gap) (a.follow (route x b)).logs

omit [NeZero M] in
theorem Entries.start (z : S.Entries B x a n r) (b V)
    (reach : S.family.AxisReach (entry b)) (seed : S.initial b = some V) :
    Ready (S.frame B x a n (entry b)) V n r d (bandRows n S.gap) (S.labels x a n (entry b)) := by
  rw [frame_entry]
  exact z b V reach seed

/-- The band field of the lattice data needs no child tests. -/
theorem Entries.band (z : S.Entries B x a n r) (fine : S.Fine n r)
    {c : Bool} (act : S.family.Active p c) :
    Nonempty (PlacedBand r (S.frame B x a n p).terms
      (S.frame B x a n (S.family.child p true)).terms
      (S.frame B x a n (S.family.child p false)).terms) :=
  fine.placed (S.products B x a n) z.start act

/-- The diagonal path starts on the actual axis leaf, with the same log. -/
theorem Entries.path (z : S.Entries B x a n r) (fine : S.Fine n r)
    (live : S.family.Live p e U) :
    S.family.AxisReach (entry p.1) ∧
    BandPath n r (B.follow (route x p.1)) (a.follow (route x p.1)).logs p.2.val.length
      (S.frame B x a n p) (S.labels x a n p) := by
  induction live with
  | @start b _ V reach seed =>
    obtain ⟨hb, -, _⟩ := S.seed_iff.mp seed
    have eq : b = entry b.1 := Prod.ext rfl (Subtype.ext hb)
    rw [eq] at reach ⊢
    rw [frame_entry]
    exact ⟨reach, .refl⟩
  | @step b l V y live safe mid s ih =>
    have act : S.family.Active b y.2 := ⟨_, _, y, live, safe, mid, rfl⟩
    obtain ⟨m, ht, _⟩ := fine.split live safe mid
    have model := (fine.descend (S.products B x a n) z.start live).model _ ht
    obtain ⟨left, right⟩ := S.products B x a n act s
    rw [(S.cons_next act s).1, (S.cons_next act s).2, left, right]
    refine ⟨ih.1, ?_⟩
    cases s
    · exact ih.2.step model m.band false
    · exact ih.2.step model m.band true

/-- A single root inventory suffices on every live branch. With at most
`h` preliminary cuts and `d` extractions the bound is independent of the
period and of the number of exterior assignments. -/
theorem Entries.census (z : S.Entries B x a n r) (fine : S.Fine n r)
    {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} (root : a.Realized E G T F r B)
    (clear : ∀ b, S.family.AxisReach (entry b) → B.ClearAlong r (route x b))
    (live : S.family.Live p e U) :
    ∃ (R : Finset (WallInterval M)) (A : WallInterval M → SlitCopy M)
      (w : SharedCopies E G T F (S.frame B x a n p).terms (S.labels x a n p)),
      R.card ≤ a.slits.card * 2 ^ (h + d) ∧
      ∀ q, ∀ hq : q ∈ (S.frame B x a n p).terms,
        q.2.Regular r ∧ (w.record q hq).Census r R A := by
  obtain ⟨reach, path⟩ := z.path fine live
  have axis := root.follow (clear _ reach)
  obtain ⟨w, _, _, _, census⟩ := axis.copies
  obtain ⟨R, A, w', bound, hc⟩ :=
    path.census w fun q hq ↦ ⟨axis.regular q hq, census q hq⟩
  refine ⟨R, A, w', bound.trans ?_, hc⟩
  have size : (route (M := M) x p.1).length ≤ h := by
    simpa only [route, axisCuts, List.length_map, List.length_reverse] using p.1.1.property
  refine (Nat.mul_le_mul_right _ (a.card_le _)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add size p.2.property))

end StatMech.Tiles.AngularFamily.Schedule
