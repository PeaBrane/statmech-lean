module

public import StatMech.FK.Tiles.BandSurface
public import StatMech.FK.Tiles.DiagonalModel
public import StatMech.FK.Tiles.SlitEndpoints

/-!
# Whole slits in diagonal norm children

A single test at the origin of a slit selects both banks and all three price tags.
The same test determines the complete wall array of each exterior product. The
lifted clearance gives a common exterior for a collar of the entire slit, even
where the two cuts have different antipodal seams.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M r : ℕ} {S : Finset (WallInterval M)} {s : WallInterval M} {D E : Diagram M}
  {k l : ZMod M} {lower : Bool} {p : Flag M → Prop}

private theorem bank_step (f : Flag M) : Near 1 f.1 (opp f).1 := by
  have h := near_place (f := f) (A := (0, 0)) (A' := (0, -1)) (R := 1) (by simp) (by simp)
  change Near 1 (lift f (0, 0) 3).1 (lift f (0, -1) 1).1 at h
  simpa only [lift_zero, ← opp_along_eq_lift, along_zero] using h

private theorem origin_wall (hw : D.wall = WallInterval.wall S) (hs : s ∈ S) :
    D.wall s.origin :=
  (WallInterval.wall_iff hw).mpr ⟨s, hs, false, 0, le_rfl, by omega,
    by simp [WallInterval.edge, along_zero]⟩

/-- Wall neighbors stay on the same side, first along the slit and then across it.
There is no bound on the number of steps in terms of the clearance. -/
theorem WallRegion.slit_edge_iff (h : WallRegion k D p) (hw : D.wall = WallInterval.wall S)
    (hs : s ∈ S) (b : Bool) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ s.span) :
    p (s.edge b x) ↔ p s.origin := by
  have wall (c : Bool) (y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ s.span) : D.wall (s.edge c y) :=
    (WallInterval.wall_iff hw).mpr ⟨s, hs, c, y, hy, hy', rfl⟩
  have step {f g : Flag M} (hf : D.wall f) (hg : D.wall g) (hn : Near 1 f.1 g.1) :
      p g ↔ p f :=
    ⟨fun hp ↦ h.collar _ hg hp _ (near_symm hn), fun hp ↦ h.collar _ hf hp _ hn⟩
  have bank (i : ℕ) (hi : i ≤ s.span) : p (s.edge false i) ↔ p s.origin := by
    induction i with
    | zero => simp [WallInterval.edge, along_zero]
    | succ i ih =>
      refine Iff.trans (step (wall false i (by omega) (by omega))
        (wall false (i + 1 : ℕ) (by omega) (by omega)) ?_) (ih (by omega))
      rw [Nat.cast_add, Nat.cast_one, ← WallInterval.along_edge]
      exact near_along _ (by simp)
  have first (y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ s.span) : p (s.edge false y) ↔ p s.origin := by
    simpa only [Int.toNat_of_nonneg hy] using bank y.toNat (by omega)
  cases b
  · exact first x hx hx'
  exact (step (wall false (s.span - x) (by omega) (by omega)) (wall true x hx hx')
    (bank_step _)).trans (first _ (by omega) (by omega))

/-- The two actual torus half tests partition the slits, including near the far seams. -/
theorem WallGap.slit_partition [NeZero M] (h : D.WallGap k l) (hw : D.wall = WallInterval.wall S)
    (hs : s ∈ S) : bandHalf l false s.origin ↔ ¬bandHalf k true s.origin :=
  (h.copies D D).partition _ (origin_wall hw hs)

namespace WallInterval

/-- The complete family in the child, with the orientation of each mirror restored. -/
def bandCopies (S : Finset (WallInterval M)) (k : ZMod M) (lower : Bool) :
    Finset (WallInterval M) :=
  let K := S.filter fun s ↦ bandHalf k lower s.origin
  K ∪ K.image (fun s ↦ s.reflected (diagFlag k))

/-- Diagonal reflection is injective on entire slits, independent of the wall array. -/
theorem diag_reflected_injective (k : ZMod M) :
    Function.Injective (fun s : WallInterval M ↦ s.reflected (diagFlag k)) := by
  apply Function.Involutive.injective
  rintro ⟨f, n⟩
  exact congrArg (fun g ↦ WallInterval.mk g n) (diagTip_involutive k f)

private theorem mirror_edge (s : WallInterval M) (k : ZMod M) (b : Bool) (x : ℤ) :
    (s.reflected (diagFlag k)).edge (!b) (s.span - x) = diagFlag k (s.edge b x) := by
  have hm := BankReflection.diagonal k
  cases b <;> simp [edge, reflected, hm.along_opp, hm.swap, opp_opp]

private theorem drawn_iff (D : Diagram M) (S : Finset (WallInterval M)) (f : Flag M) :
    wall S f ↔ ∃ s ∈ S, ∃ b x, 0 ≤ x ∧ x ≤ (s.span : ℤ) ∧ f = s.edge b x :=
  wall_iff (D := { D with wall := wall S }) rfl

end WallInterval

open WallInterval

/-- Filtering whole slits gives exactly the retained parent flags. -/
theorem WallRegion.slit_retained (h : WallRegion k D p) (hw : D.wall = WallInterval.wall S)
    (f : Flag M) :
    WallInterval.wall (S.filter fun s ↦ p s.origin) f ↔ D.wall f ∧ p f := by
  rw [drawn_iff D, WallInterval.wall_iff hw]
  constructor
  · rintro ⟨u, hu, b, x, hx, hx', rfl⟩
    obtain ⟨hs, hp⟩ := mem_filter.mp hu
    exact ⟨⟨u, hs, b, x, hx, hx', rfl⟩, (h.slit_edge_iff hw hs b hx hx').mpr hp⟩
  rintro ⟨⟨u, hu, b, x, hx, hx', rfl⟩, hp⟩
  exact ⟨u, mem_filter.mpr ⟨hu, (h.slit_edge_iff hw hu b hx hx').mp hp⟩, b, x, hx, hx', rfl⟩

/-- No retained slit can equal a mirror, even when the banks are unmarked. -/
theorem WallRegion.slit_disjoint (h : WallRegion k D p) (hw : D.wall = WallInterval.wall S) :
    let K := S.filter fun s ↦ p s.origin
    Disjoint K (K.image (fun s ↦ s.reflected (diagFlag k))) := by
  intro K
  refine disjoint_left.mpr fun t ht ht' ↦ ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht'
  obtain ⟨hs, hp⟩ := mem_filter.mp hu
  have ha := h.apart _ (h.collar _ (origin_wall hw hs) hp _ (bank_step _))
  rw [(BankReflection.diagonal k).swap] at ha
  exact ha (mem_filter.mp ht).2

/-- The child wall is the union of whole retained slits and their reflected images,
with no additional wall flag at either join. -/
theorem WallSide.slit_wall (h : WallSide k D E (bandHalf k lower))
    (hw : D.wall = WallInterval.wall S) : E.wall = WallInterval.wall (bandCopies S k lower) := by
  funext f
  apply Bool.eq_iff_iff.mpr
  rw [h.wall_iff, ← h.slit_retained hw, ← h.slit_retained hw]
  simp only [drawn_iff D]
  constructor
  · rintro (⟨u, hu, b, x, hx, hx', he⟩ | ⟨u, hu, b, x, hx, hx', he⟩)
    · exact ⟨u, mem_union_left _ hu, b, x, hx, hx', he⟩
    refine ⟨u.reflected (diagFlag k), mem_union_right _
      (mem_image.mpr ⟨u, hu, rfl⟩), !b, u.span - x, by omega, ?_, ?_⟩
    · change (u.span : ℤ) - x ≤ u.span
      omega
    rw [mirror_edge, ← he, diagFlag_involutive k f]
  rintro ⟨u, hu, b, x, hx, hx', rfl⟩
  rcases mem_union.mp hu with hu | hu
  · exact .inl ⟨u, hu, b, x, hx, hx', rfl⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  change x ≤ (v.span : ℤ) at hx'
  have he := mirror_edge v k (!b) (v.span - x)
  rw [Bool.not_not, sub_sub_cancel] at he
  rw [he, diagFlag_involutive k]
  exact .inr ⟨v, hv, !b, v.span - x, by omega, by omega, rfl⟩

variable {N L R : Comb M} {d a : ℂ × Diagram M}
  {xs : List (FeatureLog M)} {T F : Flag M → ℝ} {G : ℝ → ℝ}

/-- Retention in the band product of actual exterior choices is determined by the
parent wall alone. This holds for any list of off-wall tags in the child. -/
theorem BoxFrame.bandSide_slit_wall {B : BoxFrame M} (hd : d ∈ B.terms)
    (ha : a ∈ (B.bandSide k lower xs).terms) (hw : d.2.wall = WallInterval.wall S)
    (hr : WallRegion k d.2 (bandHalf k lower)) :
    a.2.wall = WallInterval.wall (bandCopies S k lower) := by
  rw [B.bandSide_copy k lower xs hd ha]
  exact (hr.copies a.2).slit_wall hw

open Inventory.Projected Inventory.Projected.LatticeBand

variable [NeZero M] {P : Inventory.Projected} {n : ℕ} {t lo hi : ℤ}

/-- The lifted wall test used by the diagonal model controls a common exterior
for the entire slit, including both banks of each gap and the opposite seam. -/
theorem Inventory.Projected.LatticeBand.slit_collar (h : P.LatticeBand n r t lo hi)
    (hw : D.wall = WallInterval.wall S) (hp : ∀ f, D.wall f → NearProtected P n r lo hi f.1)
    (hs : s ∈ S) :
    (∀ (b : Bool) (x : ℤ), 0 ≤ x → x ≤ s.span → ∀ g : Flag M,
      Near (4 * r + 2) (s.edge b x).1 g.1 → bandInterior lo true g ∧ ¬bandHalf hi false g) ∨
    (∀ (b : Bool) (x : ℤ), 0 ≤ x → x ≤ s.span → ∀ g : Flag M,
      Near (4 * r + 2) (s.edge b x).1 g.1 → bandInterior hi false g ∧ ¬bandHalf lo true g) := by
  have gap : D.WallGap lo hi := fun f hf ↦ h.near_gap (hp f hf)
  have sides := gap.copies D D
  have collar (b : Bool) (x : ℤ) (hx : 0 ≤ x) (hx' : x ≤ s.span) :
      Exterior (4 * r + 2) lo hi (s.edge b x).1 := by
    obtain ⟨_, hv, hn⟩ := hp _ ((wall_iff hw).mpr ⟨s, hs, b, x, hx, hx', rfl⟩)
    exact (h.protected_collar hv).box hn
  have self (f : Flag M) : Near (4 * r + 2) f.1 f.1 :=
    ⟨0, 0, by simp; omega, by simp; omega, by simp [move]⟩
  rcases gap _ (origin_wall hw hs) with hl | hu
  · left
    intro b x hx hx'
    have hb := (sides.left.slit_edge_iff hw hs b hx hx').mpr hl.1.mem_half
    exact (collar b x hx hx').resolve_right fun c ↦ (c _ (self _)).2 hb
  right
  intro b x hx hx'
  have hb := (sides.right.slit_edge_iff hw hs b hx hx').mpr hu.1.mem_half
  exact (collar b x hx hx').resolve_left fun c ↦ (c _ (self _)).2 hb

/-- The first free flag on either bank at either tip passes exactly the same two
half tests as the origin. This includes the fragment site by taking `b = c.bank`. -/
theorem Inventory.Projected.LatticeBand.slit_gapSite (h : P.LatticeBand n r t lo hi)
    (sep : Separated r S) (hw : D.wall = WallInterval.wall S)
    (hp : ∀ f, D.wall f → NearProtected P n r lo hi f.1)
    (hs : s ∈ S) (c : SlitCopy M) (b : Bool) :
    (bandHalf lo true (c.gapSite (s.tip b)) ↔ bandHalf lo true s.origin) ∧
    (bandHalf hi false (c.gapSite (s.tip b)) ↔ bandHalf hi false s.origin) := by
  have tip : D.TipWitness (s.tip b) ⟨c.gapSite (s.tip b), 0⟩ := by
    refine ⟨(sep.edge_mem_tipEnds_iff hw hs b (by omega) le_rfl).mpr rfl, ?_⟩
    simp only [SlitCopy.gapSite]
    split <;> simp
  have hn : Near (4 * r + 2) s.origin.1 s.origin.1 :=
    ⟨0, 0, by simp; omega, by simp; omega, by simp [move]⟩
  rcases h.slit_collar hw hp hs with side | side
  · have ha := side b s.span (by omega) le_rfl _ (tip.near (by omega))
    have ho := side false 0 le_rfl (by omega) s.origin
      (by simpa [edge, along_zero] using hn)
    exact ⟨iff_of_true ha.1.mem_half ho.1.mem_half, iff_of_false ha.2 ho.2⟩
  have ha := side b s.span (by omega) le_rfl _ (tip.near (by omega))
  have ho := side false 0 le_rfl (by omega) s.origin
    (by simpa [edge, along_zero] using hn)
  exact ⟨iff_of_false ha.2 ho.2, iff_of_true ha.1.mem_half ho.1.mem_half⟩

/-- From the wall part of the signed chart alone, both real exterior products
have the indicated slit arrays. No child geometry or prices need be supplied. -/
theorem Inventory.Projected.LatticeBand.slit_walls (h : P.LatticeBand n r t lo hi)
    {B : BoxFrame M} (hd : d ∈ B.terms) (hw : d.2.wall = WallInterval.wall S)
    (hp : ∀ f, d.2.wall f → NearProtected P n r lo hi f.1) (ys zs : List (FeatureLog M)) :
    (∀ a ∈ (B.bandSide lo true ys).terms,
      a.2.wall = WallInterval.wall (bandCopies S lo true)) ∧
    (∀ a ∈ (B.bandSide hi false zs).terms,
      a.2.wall = WallInterval.wall (bandCopies S hi false)) := by
  have gap : d.2.WallGap lo hi := fun f hf ↦ h.near_gap (hp f hf)
  have sides := gap.copies d.2 d.2
  exact ⟨fun _ ha ↦ BoxFrame.bandSide_slit_wall hd ha hw sides.left.toWallRegion,
    fun _ ha ↦ BoxFrame.bandSide_slit_wall hd ha hw sides.right.toWallRegion⟩

namespace PlacedBand

variable (u : PlacedBand r N L R)

private theorem slit_tag (hd : d ∈ N) (hw : d.2.wall = WallInterval.wall S) (hs : s ∈ S)
    {b : Bool} {x : FeatureLog M} (ht : d.2.TipWitness (s.tip b) x)
    (hx : x ∈ u.ys ++ u.zs) :
    (x ∈ u.ys ↔ bandHalf u.lo true s.origin) ∧ (x ∈ u.zs ↔ bandHalf u.hi false s.origin) := by
  have gap := u.gap d hd
  have sides := gap.copies d.2 d.2
  have hl (hy : x ∈ u.ys) : bandHalf u.lo true s.origin :=
    (sides.left.slit_edge_iff hw hs b (by omega) le_rfl).mp ((u.tip_side hd ht).1 hy)
  have hr (hz : x ∈ u.zs) : bandHalf u.hi false s.origin :=
    (sides.right.slit_edge_iff hw hs b (by omega) le_rfl).mp ((u.tip_side hd ht).2 hz)
  have ex := gap.slit_partition hw hs
  have mem := List.mem_append.mp hx
  exact ⟨⟨hl, fun h ↦ mem.resolve_right fun hz ↦ ex.mp (hr hz) h⟩,
    ⟨hr, fun h ↦ mem.resolve_left fun hy ↦ ex.mp h (hl hy)⟩⟩

/-- Both tips and the original fragment price use exactly the same interval
filter in the two lists defining the diagonal children. The fragment may be
carried by either tip, and its price need not distinguish the occurrence. -/
theorem slit_tags (hd : d ∈ N) {z : CopyRecord E d.2 G T F xs}
    {A : WallInterval M → SlitCopy M} (hc : z.Census r S A)
    (hp : xs.Perm (u.ys ++ u.zs)) (hs : s ∈ S) :
    (∀ b, ((A s).tipCopy s T b).tag ∈ u.ys ↔ bandHalf u.lo true s.origin) ∧
    (∀ b, ((A s).tipCopy s T b).tag ∈ u.zs ↔ bandHalf u.hi false s.origin) ∧
    (((A s).fragmentCopy s F).tag ∈ u.ys ↔ bandHalf u.lo true s.origin) ∧
    (((A s).fragmentCopy s F).tag ∈ u.zs ↔ bandHalf u.hi false s.origin) := by
  have tips (b : Bool) :=
    let ht := hc.tips.mem_iff.mpr (List.mem_map.mpr
      ⟨(s, b), mem_toList.mpr (mem_product.mpr ⟨hs, mem_univ _⟩), rfl⟩)
    u.slit_tag hd hc.wall hs (b := b) (z.tip _ ht).2.1
      (hp.mem_iff.mp (z.labels.mem_iff.mpr (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩)))))
  have hf := hc.fragments.mem_iff.mpr (List.mem_map.mpr ⟨s, mem_toList.mpr hs, rfl⟩)
  exact ⟨fun b ↦ (tips b).1, fun b ↦ (tips b).2,
    u.slit_tag hd hc.wall hs (b := (A s).bank) (z.fragment _ hf).2.1
      (hp.mem_iff.mp (z.labels.mem_iff.mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨_, hf, rfl⟩))))⟩

end PlacedBand
end StatMech.Tiles.Diagram
