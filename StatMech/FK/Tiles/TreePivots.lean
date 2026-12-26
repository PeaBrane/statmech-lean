module

public import StatMech.FK.Tiles.CutDrawing
public import StatMech.FK.Tiles.SourceSeparation

/-!
# The same signed cuts in every volume

Compute both signed cuts from the seed data and the mesh. Starting at the
axis leaves, it suffices to check the occupied chart and the diagonal model
there. All later tests, including those on the opposite seams, propagate
along the actual products. No condition is needed on a dummy edge.
-/

@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.Inventory Diagram.Inventory.Projected
open Diagram.BoxFrame Diagram.BoxFrame.DiagonalModel Diagram.FeatureLog

variable {J α : Type} {h d M n r e : ℕ} (S : Schedule J α h d)
  {p : Address J α h d} {U : Projected} {x : ℝ × Bool}

/-- The median row if the address is used, with zero as an unused default. -/
def pivot (n : ℕ) (p : Address J α h d) : ℤ :=
  if h : ∃ t : ℤ, ∃ k V c, S.family.Live p (k + 1) V ∧ Median V ((t : ℝ) / n, c) then
    h.choose
  else 0

theorem pivot_eq {t : ℤ} {c : Bool} (hn : 0 < n) (live : S.family.Live p (e + 1) U)
    (mid : Median U ((t : ℝ) / n, c)) : S.pivot n p = t := by
  unfold pivot
  split
  next hex =>
    obtain ⟨k, V, c', live', mid'⟩ := hex.choose_spec
    exact (live'.row_unique live mid' mid S.splitIndex hn).2.2.1
  next bad => exact (bad ⟨t, e, U, c, live, mid⟩).elim

/-- The lower and upper signed intercepts in row units. -/
def levels (n : ℕ) (a : Address J α h d × Bool) : ℤ :=
  if a.2 then S.pivot n a.1 - bandRows n S.gap else S.pivot n a.1 + bandRows n S.gap

/-- The complementary lists are selected at the lower cut, before reflection. -/
def selected (n : ℕ) (p : Address J α h d) (s : Bool) (xs : List (FeatureLog M)) :=
  if s then lowerTags (S.levels n (p, true)) xs else upperTags (S.levels n (p, true)) xs

/-- Mesh and grid conditions used at all the nodes. -/
structure Fine (n r : ℕ) : Prop where
  grid : S.family.GridSeeds n
  width : S.width = bandWidth n S.gap
  mesh : 0 < n
  radius : 2 ≤ r
  fine : 8 * (8 * (r : ℝ) + 16) ≤ n * S.gap

variable {S}

theorem Fine.split (f : S.Fine n r) (live : S.family.Live p (e + 1) U)
    (safe : U.Safe S.family.gap) (mid : Median U x) :
    S.family.MedianBand n r p e U (S.pivot n p)
      (S.pivot n p - bandRows n S.gap) (S.pivot n p + bandRows n S.gap) x.2 ∧
    U.GridRow n (S.pivot n p) ∧
    ∀ s : Bool, (if s then x.1 - S.family.width else x.1 + S.family.width) =
      (S.levels n (p, s) : ℝ) / n := by
  obtain ⟨t, ht, m⟩ := live.medianBand safe mid f.grid f.width f.mesh f.fine
  have eq := S.pivot_eq f.mesh live m.pivot
  refine ⟨by rw [eq]; exact m, ?_, ?_⟩
  · obtain ⟨a, b, hh, _⟩ := m.pivot
    exact .inr ⟨x.2, by rw [hh, eq]; simp⟩
  · intro s
    have hw : S.family.width = bandWidth n S.gap := f.width
    cases s <;> simp [levels, ht, eq, hw, bandWidth, add_div, sub_div]

/-- The tests at a seed. The extra unit of depth gives a chart even at a
terminal node, where no further cut is required. -/
structure Ready (B : BoxFrame M) (U : Projected) (n r e : ℕ) (m : ℤ)
    (xs : List (FeatureLog M)) : Prop where
  centers : Nonempty (B.CenterRows U n)
  sources : B.boxes.HasSources
  room : B.DiagonalRoom U n r m.natAbs (e + 1)
  model : ∀ t, U.GridRow n t → B.DiagonalModel U n r (t - m) (t + m) xs

variable [NeZero M] {B : Address J α h d → BoxFrame M}
  {labels : Address J α h d → List (FeatureLog M)}

/-- The actual products and price labels, tested only at active parents. -/
def Products (S : Schedule J α h d) (n : ℕ) (B : Address J α h d → BoxFrame M)
    (labels : Address J α h d → List (FeatureLog M)) : Prop :=
  ∀ ⦃p c⦄, S.family.Active p c → ∀ s,
    let k := S.levels n (p, s)
    let ys := S.selected n p s (labels p)
    B (S.family.child p s) = (B p).bandSide k s ys ∧
    labels (S.family.child p s) = copies (diagFlag k) ys

/-- All active descendants inherit the same tests from the axis leaves. -/
theorem Fine.descend (f : S.Fine n r) (prod : S.Products n B labels)
    (start : ∀ a V, S.family.AxisReach (entry a) → S.initial a = some V →
      Ready (B (entry a)) V n r d (bandRows n S.gap) (labels (entry a)))
    (live : S.family.Live p e U) :
    Ready (B p) U n r e (bandRows n S.gap) (labels p) := by
  induction live with
  | @start a u V reach seed =>
    obtain ⟨ha, rfl, hi⟩ := S.seed_iff.mp seed
    have ea : a = entry a.1 := Prod.ext rfl (Subtype.ext ha)
    exact ea.symm ▸ start a.1 V (ea ▸ reach) hi
  | @step a l V y live safe mid s ih =>
    obtain ⟨split, ht, step⟩ := f.split live safe mid
    have model := ih.model _ ht
    obtain ⟨rows⟩ := ih.centers
    obtain ⟨hc, hs, hr, hm⟩ :=
      model.next_model split.band f.radius f.mesh ih.sources rows ih.room ht s
    have active : S.family.Active a y.2 := ⟨_, _, y, live, safe, mid, rfl⟩
    obtain ⟨left, right⟩ := prod active s
    rw [step s, left, right]
    exact ⟨hc, hs, hr, hm⟩

/-- Both true norm children form a placed band at every active address. -/
theorem Fine.placed (f : S.Fine n r) (prod : S.Products n B labels)
    (start : ∀ a V, S.family.AxisReach (entry a) → S.initial a = some V →
      Ready (B (entry a)) V n r d (bandRows n S.gap) (labels (entry a)))
    {c : Bool} (active : S.family.Active p c) :
    Nonempty (PlacedBand r (B p).terms (B (S.family.child p true)).terms
      (B (S.family.child p false)).terms) := by
  rw [(prod active true).1, (prod active false).1]
  obtain ⟨_, _, _, live, safe, mid, rfl⟩ := active
  obtain ⟨m, ht, _⟩ := f.split live safe mid
  exact ⟨((f.descend prod start live).model _ ht).placedBand m.band⟩

end StatMech.Tiles.AngularFamily.Schedule
