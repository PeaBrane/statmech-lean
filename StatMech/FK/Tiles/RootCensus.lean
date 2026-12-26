module

public import StatMech.FK.Tiles.LatticeRoot
public import StatMech.FK.Tiles.ShellSurface
public import StatMech.FK.Tiles.SlitEndpoints

/-!
# The physical slit census of the eight initial terms

Take the point, tip and fragment lists from the original wall before inserting either
marked step. The same three lists give a full census in every term, even if a tip
and its fragment have equal or zero prices at the same gap. A single cap completion
and checkerboard smoothing also suffice for all eight terms.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles
open Diagram

namespace Diagram

variable {M r : ℕ} [NeZero M] {D : Diagram M} {S : Finset (WallInterval M)}
  {s : WallInterval M}

/-- The forward tip is the last side on the original bank. The other tip is the first
side viewed from the opposite bank, with its gap one step before the origin. -/
theorem SlitCopy.initial_tips (D : Diagram M) (s : WallInterval M) (T : Flag M → ℝ) :
    let e := along s.origin s.span
    (initial D s).tipCopy s T false = ⟨e, e, along s.origin (s.span + 1), T e⟩ ∧
    (initial D s).tipCopy s T true =
      ⟨opp s.origin, opp s.origin, opp (along s.origin (-1)), T (opp s.origin)⟩ := by
  have he : along (opp s.origin) 1 = opp (along s.origin (-1)) := by
    simpa [along_zero] using along_opp_along s.origin 0 1
  simp only [tipCopy, initial_origin]
  simp [initial, gapSite, WallInterval.tip, WallInterval.edge, he, along_zero, along_add]

/-- The east or north terminal carries the fragment price on the very same gap flag
as its tip. This choice depends on the direction of the first flag alone. -/
theorem SlitCopy.initial_fragment (hs : WallInterval.Separated r S)
    (hw : D.wall = WallInterval.wall S) (hi : s ∈ S) (F : Flag M → ℝ) :
    (initial D s).fragmentCopy s F =
      (initial D s).tipCopy s F (decide (2 ≤ s.origin.2.val)) := by
  have ht : s.tip false ∈ D.tipEnds :=
    (hs.edge_mem_tipEnds_iff hw hi false (by omega) le_rfl).mpr rfl
  have hb : s.initialBank D = decide (2 ≤ s.origin.2.val) := by
    simp only [WallInterval.initialBank, fragmentEnds, mem_filter, ht, true_and, not_lt]
    rfl
  rw [← hb, tipCopy, initial_origin]
  rfl

omit [NeZero M] in
/-- At each terminal the two wall banks agree. The next side is sewn, so its two
flags are free of sources and carry opposite arrows in every fitting assignment. -/
theorem WallInterval.Separated.sewn_tip (hs : WallInterval.Separated r S)
    (hw : D.wall = WallInterval.wall S) (hi : s ∈ S) (hD : D.Regular r) (b : Bool) :
    let f := along (s.tip b) 1
    D.SameBanks (s.tip b) ∧ D.wall f = false ∧ D.wall (opp f) = false ∧
      D.source f = none ∧ D.source (opp f) = none ∧ ∀ c, D.Fits c → c (opp f) = !c f := by
  intro f
  have wt : D.wall (s.tip b) :=
    (wall_iff hw).mpr ⟨s, hi, b, s.span, by omega, le_rfl, rfl⟩
  have wf : D.wall f = false := (hs.tipRun hw hi b).front
  have sf : D.source f = none := by
    by_contra h
    have hn : Near (4 * r) (s.tip b).1 f.1 :=
      near_along _ (by have := hs.pos; simp; omega)
    exact Bool.false_ne_true ((hD.source_far f _ h (near_symm hn)).1.symm.trans wt)
  refine ⟨hD.tip _ wt (.inl wf), wf, (hD.wall_opp f).trans wf, sf,
    (hD.source_opp f).trans sf, fun c hc ↦ ?_⟩
  simpa only [sf] using hc f wf

end Diagram

namespace TorusStencil

variable {t : TorusStencil} {lam : ℝ} {J r : ℕ} {f g : Flag t.M}
  (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b f g)
  (G : ℝ → ℝ) (T F : Flag t.M → ℝ) {S : Finset (WallInterval t.M)}

include hg in
/-- Labeling and inserting the two marked steps preserve the physical wall,
its bases and wire colors, and the signed charges of all distant points. -/
theorem initial_preserves (p) (hp : p ∈ (t.initial lam G T F).terms) :
    p.2.Regular r ∧ p.2.wall = t.D.wall ∧ p.2.high = t.D.high ∧
      (∀ w, t.D.wall w → p.2.base w = t.D.base w) ∧
      ∀ v, (p.2.Point v ↔ t.D.Point v) ∧ (t.D.Point v → p.2.charge v = t.D.charge v) := by
  simp only [initial, stencilTerms, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨e, -, i, -, j, -, rfl⟩ := hp
  have h := hg.retag (FeatureLog.tags (t.D.featureLogs G T F))
  refine ⟨(h.left e i).term_regular h.regular h.source (h.right j) (h.apart e i j),
    rfl, rfl, ?_, (h.left e i).term_point (lam := lam) h.regular h.source (h.right j)⟩
  intro w hw
  exact ite_eq_left hw

/-- One copy of each original feature, shared across the actual marked terms.
Every projection to a term uses the canonical lists of the unmarked diagram. -/
def initialCopies (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b f g) :
    SharedCopies t.D G T F (t.initial lam G T F).terms (t.D.featureLogs G T F) := by
  let hc := t.D.carries_featureLogs G T F
  let z := CopyRecord.initial hc rfl (fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
  let c (p) (hp : p ∈ (t.initial lam G T F).terms) :=
    CopyRecord.initial (hc.stencil p hp) (initial_preserves hg G T F p hp).2.1
      (initial_preserves hg G T F p hp).2.2.2.2
  refine ⟨z.points, z.tips, z.fragments, by simp [initial, stencilTerms], hc.stencil, z.labels,
    fun p hp ↦ (c p hp).sites, ?_, ?_, ?_⟩
  · simp only [z, CopyRecord.initial, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv, _, .inl rfl, (PointTag.stencil hg G T F).mpr hv⟩
  · exact fun x hx ↦ ⟨(z.tip x hx).1, (z.tip x hx).2.2, fun p hp ↦ ((c p hp).tip x hx).2.1⟩
  exact fun x hx ↦ ⟨(z.fragment x hx).1, (z.fragment x hx).2.2,
    fun p hp ↦ ((c p hp).fragment x hx).2.1⟩

variable (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S)

include hg hs hw in
/-- Each projection of the common record is a full census of the original separated
intervals. The enumeration uses flags and original runs independently of all costs. -/
theorem initial_census (p) (hp : p ∈ (t.initial lam G T F).terms) :
    p.2.Regular r ∧ ((initialCopies G T F hg).record p hp).Census r S (SlitCopy.initial t.D) := by
  obtain ⟨hr, hd, -, -, hq⟩ := initial_preserves hg G T F p hp
  exact ⟨hr, CopyRecord.Census.root hs hw ((t.D.carries_featureLogs G T F).stencil p hp) hd hq⟩

include hg hs hw in
/-- One cap completion and one deficit bound for the original reference and all eight
terms. The exponent counts two tips per interval and four pairs of marked banks. -/
theorem initial_reference :
    ∃ cap, t.D.Reference cap (checker hg.regular.even 0) (6 + 2 * S.card) ∧
      ∀ p ∈ (t.initial lam G T F).terms,
        p.2.Reference cap (checker hg.regular.even 0) (6 + 2 * S.card) := by
  obtain ⟨cap, hc⟩ := exists_caps hg.regular
  refine ⟨cap, slit_reference hg.regular hc (hs.finiteSlits hw) ?_, fun p hp ↦ ?_⟩
  · rw [(hs.counts hw).1, hg.marks]
    omega
  obtain ⟨hr, hz⟩ := initial_census hg G T F hs hw p hp
  obtain ⟨-, hd, hh, -⟩ := initial_preserves hg G T F p hp
  apply hz.reference hr
  · exact ⟨by rw [hd]; exact hc.wall, by rw [hd, hh]; exact hc.next⟩
  have hm : #{v | p.2.Mark v} = 8 := by
    unfold Mark
    rw [hd, hh]
    exact hg.marks
  rw [hm]
  omega

include hs hw in
/-- A placed polygon with separated slits gives a nonempty physical wall, a shared
census and one checkerboard reference. Every marked term has the original labeled
budget, with no hypothesis on its price or on a partition function. -/
theorem initial_census_of_polygon {ι : Type*} [Fintype ι] {P : PolygonRoutes t.M ι}
    {a : Fin 4 → Fin 4} {u v : ChargeList lam}
    (h : t.D.Polygon lam r P a u v) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (start : t.v = P.vertex 0)
    (left : ∀ e i : Fin 2, t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (polygonBank P.vertex a 0 false))
    (right : ∀ j : Fin 2, t.D.Leaves r t.v (t.m ++ List.replicate j t.b) t.b
      (polygonBank P.vertex a 0 true))
    (apart : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
      (t.m ++ List.replicate j t.b) t.b) :
    S.Nonempty ∧ ∃ (z : SharedCopies t.D G T F (t.initial lam G T F).terms
        (t.D.featureLogs G T F)) (cap : Flag t.M → Flag t.M),
      t.D.Reference cap (checker h.even 0) (6 + 2 * S.card) ∧
      ∀ p, ∀ hp : p ∈ (t.initial lam G T F).terms, p.2.Regular r ∧
        (z.record p hp).Census r S (SlitCopy.initial t.D) ∧
        p.2.Reference cap (checker h.even 0) (6 + 2 * S.card) ∧
        budget lam p.2 = budget lam (t.labeled G T F).D := by
  have geo : Geometry lam (u.entries.card + v.entries.card) r t.D t.v t.l t.m t.a t.b
      (polygonBank P.vertex a 0 false) (polygonBank P.vertex a 0 true) := by
    rw [start]
    exact h.geometry h₀ h₁ (by rw [← start]; exact left) (by rw [← start]; exact right)
      (by rw [← start]; exact apart) le_rfl
  obtain ⟨s, hi, -⟩ := (WallInterval.wall_iff hw).mp (h.bank_wall 0 false)
  obtain ⟨cap, hc, href⟩ := initial_reference geo G T F hs hw
  refine ⟨⟨s, hi⟩, initialCopies G T F geo, cap, hc, fun p hp ↦ ?_⟩
  obtain ⟨hr, hz⟩ := initial_census geo G T F hs hw p hp
  exact ⟨hr, hz, href p hp, tagCost_stencil _ _ p hp⟩

end TorusStencil
end StatMech.Tiles
