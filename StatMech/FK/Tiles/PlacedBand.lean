module

public import StatMech.FK.Tiles.WallWitness

/-!
# Using the same diagonals for the walls, charges and baseline

In a norm step the two child walls are built by copying opposite sides of a vacant
band. Transport the original feature labels by those very same reflections. Their
locations need only stay on the retained sides, including the gap flags at tips.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram
open FeatureLog

variable {M : ℕ} [NeZero M] {r : ℕ} {N L R : Comb M} {k : ZMod M}

omit [NeZero M] in
/-- A wall patch copies the off-wall status of each tag as well as the wall. -/
theorem WallSide.carries {D E : Diagram M} {p : Flag M → Prop} {xs : List (FeatureLog M)}
    (h : WallSide k D E p) (hfree : ∀ x ∈ xs, D.wall x.site = false)
    (hside : ∀ x ∈ xs, p x.site)
    (ht : E = E.retag (tags (copies (diagFlag k) xs))) :
    E.Carries (copies (diagFlag k) xs) := by
  have hc : (E.retag (tags (copies (diagFlag k) xs))).Carries (copies (diagFlag k) xs) := by
    apply carries_copies_retag
    intro x hx
    obtain ⟨a, b⟩ := h.patch _ (hside x hx)
    exact ⟨a.trans (hfree x hx), b.trans (hfree x hx)⟩
  exact ht.symm ▸ hc

omit [NeZero M] in
theorem WallSide.retag {D E : Diagram M} {p : Flag M → Prop} (h : WallSide k D E p)
    (t : Flag M → ℝ) : WallSide k D (E.retag t) p where
  toWallRegion := h.toWallRegion
  patch := h.patch
  cover := h.cover
  paint := by
    intro f hw hp
    obtain ⟨a, b⟩ := h.patch f hp
    simpa only [Diagram.retag, a, b, hw, ↓reduceIte] using h.paint f hw hp

omit [NeZero M] in
theorem retag_twice (E : Diagram M) (t : Flag M → ℝ) : E.retag t = (E.retag t).retag t := by
  simp [retag]
  funext f
  split <;> rfl

/-- Data of the two cut lines and the string patches left by an extraction. The
baseline labels are split once for the whole combination. Requiring the same wall
arrays also accounts for fragments which have no marks. -/
structure PlacedBand (r : ℕ) (N L R : Comb M) where
  lo : ZMod M
  hi : ZMod M
  left : L ≠ []
  right : R ≠ []
  parent : N ≠ []
  regular : ∀ p ∈ L ++ R, p.2.Regular r ∧ ‖p.1‖ ≤ 1
  size : L.length ≤ N.length ^ 2 ∧ R.length ≤ N.length ^ 2
  opposite : ∀ d ∈ N, ∀ g, d.2.string (opp g) = -d.2.string g
  gap : ∀ d ∈ N, d.2.WallGap lo hi
  pointGap : ∀ d ∈ N, ∀ v, d.2.Point v →
    (bandInterior lo true (v, 0) ∧ ¬bandHalf hi false (v, 0)) ∨
    (bandInterior hi false (v, 0) ∧ ¬bandHalf lo true (v, 0))
  stringsL : ∀ d ∈ N, ∀ a ∈ L, BandStrings lo d.2 a.2 (bandHalf lo true)
    ((univ.filter d.2.Point).filter fun v ↦ bandHalf lo true (v, 0))
  stringsR : ∀ d ∈ N, ∀ b ∈ R, BandStrings hi d.2 b.2 (bandHalf hi false)
    ((univ.filter d.2.Point).filter fun v ↦ ¬bandHalf lo true (v, 0))
  ys : List (FeatureLog M)
  zs : List (FeatureLog M)
  labels : ∀ d ∈ N, d.2.Carries (ys ++ zs)
  sitesL : ∀ x ∈ ys, bandHalf lo true x.site ∧ ¬bandHalf hi false x.site
  sitesR : ∀ x ∈ zs, bandHalf hi false x.site ∧ ¬bandHalf lo true x.site
  lower : ∀ d ∈ N, ∀ a ∈ L, a.2 =
    (d.2.copyWalls lo (bandHalf lo true) a.2).retag (tags (copies (diagFlag lo) ys))
  upper : ∀ d ∈ N, ∀ b ∈ R, b.2 =
    (d.2.copyWalls hi (bandHalf hi false) b.2).retag (tags (copies (diagFlag hi) zs))

/-- A cost carried within one tile of a protected point must go to the same child
as the point itself. This applies in particular to either flag of an incident edge. -/
theorem PlacedBand.point_side (h : PlacedBand r N L R)
    {d : ℂ × Diagram M} (hd : d ∈ N) {v : Tile M} (hv : d.2.Point v)
    {x : FeatureLog M} (hx : x ∈ h.ys ++ h.zs) (hn : Near 1 v x.site.1) :
    (x ∈ h.ys ↔ bandHalf h.lo true (v, 0)) ∧
    (x ∈ h.zs ↔ ¬bandHalf h.lo true (v, 0)) := by
  have hm := List.mem_append.mp hx
  rcases h.pointGap d hd v hv with ⟨hl, _⟩ | ⟨hr, he⟩
  · have hi : bandHalf h.lo true (v, 0) := by
      unfold bandInterior at hl
      unfold bandHalf
      omega
    have hz : x ∉ h.zs := fun hz ↦ (h.sitesR x hz).2 (hl.near hn)
    exact ⟨iff_of_true (hm.resolve_right hz) hi, iff_of_false hz (not_not.mpr hi)⟩
  · have hy : x ∉ h.ys := fun hy ↦ (h.sitesL x hy).2 (hr.near hn)
    exact ⟨iff_of_false hy he, iff_of_true (hm.resolve_left hy) he⟩

/-- The physical copy laws imply the charge multiset and the baseline identity on the
same pair of children. -/
theorem PlacedBand.wallBand (h : PlacedBand r N L R) (lam : ℝ) : WallBand lam r N L R := by
  have hpair : ∀ d ∈ N, ∀ a ∈ L, ∀ b ∈ R,
      WallPair h.lo h.hi d.2 a.2 b.2 (bandHalf h.lo true) (bandHalf h.hi false) := by
    intro d hd a ha b hb
    rw [h.lower d hd a ha, h.upper d hd b hb]
    have hp := (h.gap d hd).copies a.2 b.2
    exact ⟨hp.left.retag _, hp.right.retag _, hp.partition⟩
  refine ⟨⟨h.left, h.right, h.regular, h.size, ?_, ?_⟩, _, _, _, _, hpair⟩
  · intro d hd a ha b hb
    exact (hpair d hd a ha b hb).mirrored (h.opposite d hd)
      (fun v ↦ bandHalf h.lo true (v, 0))
      (h.stringsL d hd a ha) (h.stringsR d hd b hb)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil N h.parent
  refine ⟨_, h.ys, h.zs, diagFlag h.lo, diagFlag h.hi, List.Perm.refl _, h.labels, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil R h.right
    exact (hpair d hd a ha b hb).left.carries
      (fun x hx ↦ (h.labels d hd).offWall x (List.mem_append_left _ hx)) (fun x hx ↦ (h.sitesL x hx).1) (by
        rw [h.lower d hd a ha]; exact retag_twice _ _)
  intro b hb
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L h.left
  exact (hpair d hd a ha b hb).right.carries
    (fun x hx ↦ (h.labels d hd).offWall x (List.mem_append_right _ hx)) (fun x hx ↦ (h.sitesR x hx).1) (by
      rw [h.upper d hd b hb]; exact retag_twice _ _)

end StatMech.Tiles.Diagram
