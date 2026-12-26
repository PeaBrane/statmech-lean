module

public import StatMech.FK.Tiles.SlitBandSides
public import StatMech.FK.Tiles.SlitPartition
public import StatMech.FK.Tiles.SlitSeparation

/-!
# Slit censuses for diagonal exterior products

Split the inherited list at the lower cut. Both tips and the fragment of a slit follow its
origin into one exterior. The actual product on that side carries the original occurrences
and their reflected partners, with the same slit separation scale and opposite parity.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram
open WallInterval FeatureLog FeatureCopy

variable {M r : ℕ} {S : Finset (WallInterval M)} {A : WallInterval M → SlitCopy M}
  {D E : Diagram M} {k : ZMod M} {lower : Bool}

/-- Slits retained by one of the two diagonal half tests before doubling. -/
def WallInterval.bandRetained (S : Finset (WallInterval M)) (k : ZMod M) (lower : Bool) :=
  S.filter fun s ↦ bandHalf k lower s.origin

/-- Labels on the physical child intervals, including the parity of the gap sites. -/
def SlitCopy.bandLabels (S : Finset (WallInterval M)) (k : ZMod M) (lower : Bool)
    (A : WallInterval M → SlitCopy M) : WallInterval M → SlitCopy M :=
  child (bandRetained S k lower) (diagFlag k) A

variable [NeZero M]

/-- The two periodic margins suffice for injectivity, disjointness and separation of
the doubled family selected by the origins. -/
theorem BandClear.double_separated (h : BandClear k lower r D) (hs : Separated r S)
    (hw : D.wall = WallInterval.wall S) :
    DoubleSeparated r (bandRetained S k lower) (diagFlag k) :=
  hs.double_diagonal hw (filter_subset _ _) h
    fun f hf ↦ ((h.wallRegion.slit_retained hw f).mp hf).2

namespace BoxFrame

variable {p : BoxFrame M} {d : ℂ × Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs ys : List (FeatureLog M)} {z : CopyRecord E d.2 G T F xs}

private theorem side_census (hd : d ∈ p.terms) (hc : z.Census r S A)
    (clear : BandClear k lower r d.2)
    (ht : ∀ s ∈ S, ∀ b, ((A s).tipCopy s T b).tag ∈ ys ↔ bandHalf k lower s.origin)
    (hf : ∀ s ∈ S, ((A s).fragmentCopy s F).tag ∈ ys ↔ bandHalf k lower s.origin)
    {a : ℂ × Diagram M} (ha : a ∈ (p.bandSide k lower ys).terms)
    {w : CopyRecord E a.2 G T F (copies (diagFlag k) ys)}
    (wt : w.tips = doubled (opp ∘ diagFlag k) (diagFlag k)
      (z.tips.filter fun x ↦ decide (x.tag ∈ ys)))
    (wf : w.fragments = doubled (opp ∘ diagFlag k) (diagFlag k)
      (z.fragments.filter fun x ↦ decide (x.tag ∈ ys))) :
    w.Census r (bandCopies S k lower) (SlitCopy.bandLabels S k lower A) := by
  have h := clear.double_separated hc.separated hc.wall
  refine hc.child (test := fun x ↦ decide (x ∈ ys)) (.diagonal k) (filter_subset _ _)
    h.injective.injOn h.disjoint ?_ ?_ h.separated
    (bandSide_slit_wall hd ha hc.wall clear.wallRegion) wt wf
  · intro s hs b
    simp only [decide_eq_true_eq, mem_filter, hs, true_and, ht s hs b]
  intro s hs
  simp only [decide_eq_true_eq, mem_filter, hs, true_and, hf s hs]

namespace DiagonalModel

variable {P : Inventory.Projected} {n : ℕ} {lo hi t : ℤ}
  (m : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)

/-- Both shared records use the split of the parent occurrence list itself. -/
def bandChildCopies (hd : d ∈ p.terms) (z : CopyRecord E d.2 G T F xs) :
    SharedCopies E G T F (p.bandSide lo true (lowerTags lo xs)).terms
        (copies (diagFlag lo) (lowerTags lo xs)) ×
      SharedCopies E G T F (p.bandSide hi false (upperTags lo xs)).terms
        (copies (diagFlag hi) (upperTags lo xs)) :=
  (m.placedBand h).childCopies hd z (split_tags lo xs)

/-- Every term of each exterior product has a full census on the doubled retained slits.
The signed chart and the parent census determine both the wall and all multiplicities. -/
theorem band_census (hd : d ∈ p.terms) (hc : z.Census r S A) :
    (∀ a, ∀ ha : a ∈ (p.bandSide lo true (lowerTags lo xs)).terms,
      ((m.bandChildCopies h hd z).1.record a ha).Census r (bandCopies S lo true)
        (SlitCopy.bandLabels S lo true A)) ∧
    (∀ a, ∀ ha : a ∈ (p.bandSide hi false (upperTags lo xs)).terms,
      ((m.bandChildCopies h hd z).2.record a ha).Census r (bandCopies S hi false)
        (SlitCopy.bandLabels S hi false A)) := by
  have tags (s) (hs : s ∈ S) := (m.placedBand h).slit_tags hd hc (split_tags lo xs) hs
  constructor
  · intro a ha
    exact side_census hd hc (m.clear h (.inl rfl) true d hd)
      (fun s hs ↦ (tags s hs).1) (fun s hs ↦ (tags s hs).2.2.1) ha rfl rfl
  intro a ha
  exact side_census hd hc (m.clear h (.inr rfl) false d hd)
    (fun s hs ↦ (tags s hs).2.1) (fun s hs ↦ (tags s hs).2.2.2) ha rfl rfl

end DiagonalModel
end BoxFrame
end StatMech.Tiles.Diagram
