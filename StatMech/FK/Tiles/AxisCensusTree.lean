module

public import StatMech.FK.Tiles.AxisCensus
public import StatMech.FK.Tiles.AxisSupportTree
public import StatMech.FK.Tiles.RootCensus

/-!
# Slits and feature occurrences along axis folds

Apply the physical cuts in chronological order to the intervals and to the lists of
occurrences. At every clear prefix the resulting lists work for all summands, including
mixed terms. A diagonal extraction can therefore use the same ordered list of tags as
the last axis product, even when several tags coincide or have zero cost.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles
open Diagram

namespace Diagram.BoxFrame
open FeatureCopy FeatureLog WallInterval

/-- Physical intervals, their inherited labels and the ordered occurrences at one frame. -/
structure AxisInventory (M : ℕ) where
  slits : Finset (WallInterval M)
  labels : WallInterval M → SlitCopy M
  logs : List (FeatureLog M)
  points : List (FeatureCopy M (Tile M))
  tips : List (FeatureCopy M (Flag M))
  fragments : List (FeatureCopy M (Flag M))

namespace AxisInventory

variable {M r : ℕ} {a : AxisInventory M} {cs ds : List (Seam M × Bool)}
  {c : Seam M × Bool}

/-- A right-child bit of `false` keeps the half selected by `axisTest ... true`. -/
def child (a : AxisInventory M) (c : Seam M × Bool) : AxisInventory M :=
  let s := c.1
  let side := !c.2
  let test := axisTest s.1 s.2 side
  let m := mirror s.1 s.2
  { slits := axisCopies a.slits s.1 s.2 side
    labels := SlitCopy.child (retained a.slits s.1 s.2 side) m a.labels
    logs := copies m (a.logs.filter test)
    points := doubled (mirrorCorner s.1 s.2) m (a.points.filter fun x ↦ test x.tag)
    tips := doubled (opp ∘ m) m (a.tips.filter fun x ↦ test x.tag)
    fragments := doubled (opp ∘ m) m (a.fragments.filter fun x ↦ test x.tag) }

/-- Fold the inventory along exactly the seam and child pairs used by `BoxFrame.follow`. -/
def follow (a : AxisInventory M) (ds : List (Seam M × Bool)) : AxisInventory M :=
  ds.foldl child a

theorem follow_append (a : AxisInventory M) (cs ds : List (Seam M × Bool)) :
    a.follow (cs ++ ds) = (a.follow cs).follow ds := List.foldl_append

private theorem size_le (f : AxisInventory M → ℕ)
    (step : ∀ a c, f (a.child c) ≤ f a * 2) (a : AxisInventory M) (ds : List (Seam M × Bool)) :
    f (a.follow ds) ≤ f a * 2 ^ ds.length := by
  induction ds generalizing a with
  | nil => simp [follow]
  | cons c ds ih =>
    refine (ih (a.child c)).trans ?_
    rw [List.length_cons, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (step a c)

/-- The number of possible physical slits grows at most by a factor two per cut. -/
theorem card_le (a : AxisInventory M) (ds : List (Seam M × Bool)) :
    (a.follow ds).slits.card ≤ a.slits.card * 2 ^ ds.length := by
  refine size_le (fun a ↦ a.slits.card) (fun a c ↦ ?_) a ds
  have h : (retained a.slits c.1.1 c.1.2 (!c.2)).card ≤ a.slits.card :=
    card_le_card (filter_subset _ _)
  rw [mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add h (card_image_le.trans h))

/-- This counts occurrences with multiplicity, even for coincident sites and zero prices. -/
theorem length_le (a : AxisInventory M) (ds : List (Seam M × Bool)) :
    (a.follow ds).logs.length ≤ a.logs.length * 2 ^ ds.length := by
  refine size_le (fun a ↦ a.logs.length) (fun a c ↦ ?_) a ds
  simp only [child, copies, List.length_append, List.length_map, mul_two]
  exact Nat.add_le_add List.filter_sublist.length_le List.filter_sublist.length_le

variable [NeZero M] {E : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ} {p : BoxFrame M}

/-- The same occurrences describe the physical wall and charges of every summand.
The common record witnesses nonemptiness, even if every slit has been discarded. -/
structure Realized (a : AxisInventory M) (E : Diagram M) (G : ℝ → ℝ) (T F : Flag M → ℝ)
    (r : ℕ) (p : BoxFrame M) : Prop where
  regular : ∀ q ∈ p.terms, q.2.Regular r
  copies : ∃ z : SharedCopies E G T F p.terms a.logs,
    z.points = a.points ∧ z.tips = a.tips ∧ z.fragments = a.fragments ∧
    ∀ q, ∀ hq : q ∈ p.terms, (z.record q hq).Census r a.slits a.labels

namespace Realized

theorem separated (h : a.Realized E G T F r p) : Separated r a.slits := by
  obtain ⟨z, -, -, -, hz⟩ := h.copies
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ z.nonempty
  exact (hz q hq).separated

/-- The list sizes agree with the census of the physical wall in any term. -/
theorem counts (h : a.Realized E G T F r p) {q : ℂ × Diagram M} (hq : q ∈ p.terms) :
    a.points.length = #{v | q.2.Point v} ∧ a.tips.length = 2 * a.slits.card ∧
      a.fragments.length = a.slits.card ∧
      a.logs.length = a.points.length + 3 * a.slits.card := by
  obtain ⟨z, hp, ht, hf, hz⟩ := h.copies
  have hc := hz q hq
  have sizes := hc.separated.counts hc.wall
  have nt : z.tips.length = 2 * a.slits.card := hc.counts.1.trans sizes.1
  have nf : z.fragments.length = a.slits.card := hc.counts.2.trans sizes.2
  rw [← hp, ← ht, ← hf]
  refine ⟨by simpa using (z.sites q hq).length_eq, nt, nf, ?_⟩
  rw [z.labels.length_eq]
  simp only [List.length_append, List.length_map, nt, nf]
  omega

/-- Across both choices at any clear prefix, each slit contributes twice to the total. -/
theorem axis_card_add (h : a.Realized E G T F r p) {s : Seam M} (hc : p.Clear r s) :
    (a.child (s, false)).slits.card + (a.child (s, true)).slits.card = 2 * a.slits.card := by
  obtain ⟨z, -, -, -, hz⟩ := h.copies
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ z.nonempty
  have c := hz q hq
  have size := axis_card c.separated c.wall (hc.2 q hq) (h.regular q hq).even
  calc
    _ = 2 * (retained a.slits s.1 s.2 true).card + 2 * (retained a.slits s.1 s.2 false).card :=
      congrArg₂ Nat.add (size true) (size false)
    _ = _ := by simp [← mul_add, retained, WallInterval.keep, card_filter_add_card_filter_not]

theorem child (h : a.Realized E G T F r p) {s : Seam M} (hc : p.Clear r s) (b : Bool) :
    (a.child (s, b)).Realized E G T F r (p.child s b) := by
  obtain ⟨z, hp, ht, hf, hz⟩ := h.copies
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ z.nonempty
  have cut := hc.axis_census (hz q hq) h.regular
  have chosen : z.AxisCensus r a.slits a.labels s.1 s.2 (!b) (p.child s b).terms := by
    cases b
    · exact cut.1
    · exact cut.2
  obtain ⟨hr, w, wp, wt, wf, hw⟩ := chosen
  rw [hp] at wp
  rw [ht] at wt
  rw [hf] at wf
  exact ⟨hr, w, wp, wt, wf, hw⟩

/-- At every prefix the chosen terms are those of the actual product at that frame. -/
theorem follow_prefix (h : a.Realized E G T F r p) (hc : p.ClearAlong r ds)
    (hp : List.IsPrefix cs ds) : (a.follow cs).Realized E G T F r (p.follow cs) := by
  induction cs using List.reverseRecOn with
  | nil => exact h
  | append_singleton cs c ih =>
    rw [follow_append, BoxFrame.follow_append]
    exact (ih ((List.prefix_append cs [c]).trans hp)).child (hc hp) c.2

theorem follow (h : a.Realized E G T F r p) (hc : p.ClearAlong r ds) :
    (a.follow ds).Realized E G T F r (p.follow ds) :=
  h.follow_prefix hc ⟨[], List.append_nil _⟩

/-- A menu node needs clearance only at its strict ancestors. -/
theorem node (h : a.Realized E G T F r p) {cut : List Bool → Seam M} {u : List Bool}
    (hc : Trace.ClearPast p r cut u) :
    (a.follow (branchCuts cut u)).Realized E G T F r (p.node cut u) := by
  induction u with
  | nil => exact h
  | cons b u ih =>
    rw [branchCuts, AxisInventory.follow_append]
    exact (ih hc.1).child hc.2 b

/-- Either child at a cut of the path, including the child discarded by the schedule. -/
theorem split (h : a.Realized E G T F r p) (hc : p.ClearAlong r ds)
    (hp : List.IsPrefix (cs ++ [c]) ds) (b : Bool) :
    (a.follow (cs ++ [(c.1, b)])).Realized E G T F r ((p.follow cs).child c.1 b) := by
  rw [AxisInventory.follow_append]
  exact (h.follow_prefix hc ((List.prefix_append cs [c]).trans hp)).child (hc hp) b

end Realized
end AxisInventory
end Diagram.BoxFrame

namespace TorusStencil
open Diagram.BoxFrame

variable {t : TorusStencil} {lam : ℝ} {J r : ℕ} {f g : Flag t.M}
  (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b f g)
  (G : ℝ → ℝ) (T F : Flag t.M → ℝ) {S : Finset (WallInterval t.M)}

/-- The unreflected occurrences and labels on the eight-term root. -/
def initialInventory (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b f g)
    (S : Finset (WallInterval t.M)) : AxisInventory t.M :=
  let z := initialCopies G T F hg
  ⟨S, SlitCopy.initial t.D, t.D.featureLogs G T F, z.points, z.tips, z.fragments⟩

include hg in
theorem initial_realized (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S) :
    (initialInventory G T F hg S).Realized t.D G T F r (t.initial lam G T F) :=
  ⟨fun q hq ↦ (initial_census hg G T F hs hw q hq).1,
    initialCopies G T F hg, rfl, rfl, rfl, fun q hq ↦ (initial_census hg G T F hs hw q hq).2⟩

include hg in
/-- A clear menu history and chronological terminal folds preserve a common physical
census on the labeled stencil. The same depth controls the slit and occurrence counts. -/
theorem axis_census_path (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S)
    {cut : List Bool → Seam t.M} {u : List Bool} {ds : List (Seam t.M × Bool)}
    (hc : Trace.ClearPast (t.initial lam G T F) r cut u)
    (ht : ((t.initial lam G T F).node cut u).ClearAlong r ds) :
    let a := (initialInventory G T F hg S).follow (branchCuts cut u ++ ds)
    a.Realized t.D G T F r (((t.initial lam G T F).node cut u).follow ds) ∧
      a.slits.card ≤ S.card * 2 ^ (u.length + ds.length) ∧
      a.logs.length ≤ (t.D.featureLogs G T F).length * 2 ^ (u.length + ds.length) := by
  let a := initialInventory G T F hg S
  let cs := branchCuts cut u ++ ds
  have hl : cs.length = u.length + ds.length := by simp [cs]
  rw [BoxFrame.node_follow, ← hl]
  exact ⟨(initial_realized hg G T F hs hw).follow (hc.clearAlong ht), a.card_le cs, a.length_le cs⟩

end TorusStencil
end StatMech.Tiles
