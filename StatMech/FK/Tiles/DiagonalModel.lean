module

public import StatMech.FK.Tiles.BandProduct
public import StatMech.FK.Tiles.BandRegular
public import StatMech.FK.Tiles.LatticeBand

/-!
# Diagonal extraction of a product of stencil boxes

One signed chart controls both seams. The two exterior assignments agree at the cut by
locality, and it suffices to bound the support of the reference string at the far seam.
The same collars give regularity of both products, with a common split of the feature costs.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M n r : ℕ} {t lo hi k : ℤ} {s : Bool} {v u : Tile M} {p : BoxFrame M}
  {xs : List (FeatureLog M)}

namespace BoxFrame

/-- A pair of regular exterior terms inherits the common wall data of the full product.
The child tags need no clearance for regularity. -/
theorem bandReady_of_clear [NeZero M] {a : ZMod M}
    (reg : ∀ d ∈ p.terms, d.2.Regular r)
    (clear : ∀ d ∈ p.terms, BandClear a s r d.2)
    (flux : ∀ x y, BandFluxMatch a s ((p.exterior a s).diagram x)
      ((p.exterior a s).diagram y)) (ys : List (FeatureLog M)) : p.BandReady a s ys r := by
  refine ⟨flux, fun x y ↦ ?_⟩
  obtain ⟨_, hx⟩ := p.exterior_mem a s x
  obtain ⟨_, hy⟩ := p.exterior_mem a s y
  exact bandChild_regular (reg _ hx) (reg _ hy) (p.fixed_of_mem hx) (p.fixed_of_mem hy)
    (clear _ hx) (clear _ hy) (flux x y) _

private theorem same_away {d e : ℂ × Diagram M} (hd : d ∈ p.terms) (he : e ∈ p.terms)
    {f : Flag M} (h : ∀ i, ¬Near 2 (p.boxes.center i) f.1) : d.2.Same e.2 f := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (p.perm.mem_iff.mp hd)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp (p.perm.mem_iff.mp he)
  exact p.boxes.same x y f fun i hi ↦ (h i hi).elim

/-- The protected patches are fixed if no box can touch an incident edge of a point
or the stem of a mark. The radius three accounts for the two-step box and one side. -/
theorem bandParents_of_separated (reg : ∀ d ∈ p.terms, d.2.Regular r)
    (sep : ∀ d ∈ p.terms, ∀ v, d.2.Point v ∨ (∃ a, d.2.wall (v, a)) →
      ∀ i, ¬Near 3 (p.boxes.center i) v) : p.BandParents r := by
  have patch (d) (hd : d ∈ p.terms) (e) (he : e ∈ p.terms) (v)
      (hv : d.2.Point v ∨ (∃ a, d.2.wall (v, a))) (f : Flag M) (hn : Near 1 v f.1) :
      e.2.Same d.2 f :=
    same_away he hd fun i hi ↦ sep d hd v hv i (near_add hi (near_symm hn))
  refine ⟨reg, ?_, ?_⟩
  · intro d hd e he v hv
    have h (a) := patch d hd e he v (.inl hv) (sideAt v a) (near_sideAt le_rfl v a)
    have eq : e.2.charge v = d.2.charge v := sum_congr rfl fun a _ ↦ (h a).string
    refine ⟨eq.symm ▸ hv.1, fun a ↦ ?_⟩
    rw [(h a).wall, (h a).source]
    exact hv.2 a
  intro d hd e he f hf
  rcases hf with ⟨v, hv, a, rfl⟩ | ⟨g, hg, rfl⟩
  · exact (patch d hd e he v (.inl hv) _ (near_sideAt le_rfl v a)).string
  exact (patch d hd e he g.1 (.inr ⟨g.2, hg.1⟩) (stem g)
    (near_along g (x := 1) (by simp))).string

end BoxFrame

open Inventory.Projected
variable {P : Inventory.Projected}

namespace Inventory.Projected.LatticeBand

/-- A center of a selected stencil, or an unselected center in the protected set. -/
def CenterLift (P : Projected) (n r : ℕ) (lo hi : ℤ) (v : Tile M) : Prop :=
  ∃ z : ℤ, (z : ZMod M) = v.2 - v.1 ∧ InChart M r lo hi z ∧
    ((z : ℝ) / n ∈ P.solid ∨ ∃ b, ((z : ℝ) / n, b) ∈ P.copies)

/-- A protected feature may be recorded by a nearby tile, as for a cost placed in a gap. -/
def NearProtected (P : Projected) (n r : ℕ) (lo hi : ℤ) (v : Tile M) : Prop :=
  ∃ w, ProtectedLift P n r lo hi w ∧ Near 2 w v

private theorem chart_bound {z : ℤ} (h : P.LatticeBand n r t lo hi)
    (hc : InChart M r lo hi z) (hk : k = lo ∨ k = hi) :
    2 * (|k - z| + 8 * (r : ℤ) + 12) < (M : ℤ) := by
  have := h.pivot
  unfold InChart at hc
  rw [abs_eq_max_neg]
  omega

-- Three steps change the signed time by at most six. A negative signed height
-- represents a point strictly beyond the opposite seam, even after this displacement.
private theorem height {z : ℤ} [NeZero M] (s : Bool)
    (hz : (z : ZMod M) = v.2 - v.1) (hc : 2 * (|k - z| + 8 * (r : ℤ) + 12) < (M : ℤ))
    (hn : Near 3 v u) :
    (M < 2 * (bandHeight k s u).val) ∨
    (2 * ((bandHeight k s u).val + (8 * r + 2)) < M ∧
      |k - z| ≤ ((bandHeight k s u).val : ℤ) + 6) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hn
  rw [abs_le] at ha hb
  let d := if s then k - z + a - b else z - k + b - a
  have hd : 2 * (|d| + 8 * (r : ℤ) + 2) < (M : ℤ) ∧ |k - z| ≤ |d| + 6 := by
    simp only [d, abs_eq_max_neg] at *
    split <;> omega
  have eq : bandHeight k s (move v a b) = (d : ZMod M) := by
    cases s <;> simp [bandHeight, d, hz, move] <;> ring
  rw [eq]
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h] at hd
    have hv : ((d : ZMod M).val : ℤ) = d := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h (by omega)]
    right
    omega
  rw [abs_of_neg (by omega : d < 0)] at hd
  have hv : (((-d : ℤ) : ZMod M).val : ℤ) = -d := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  have hnz : ((-d : ℤ) : ZMod M) ≠ 0 := ZMod.val_pos.mp (by omega)
  left
  rw [show (d : ZMod M) = -((-d : ℤ) : ZMod M) by simp, ZMod.neg_val, ite_eq_right hnz]
  omega

variable [NeZero M]

/-- Both seam tests, including the pivot box. The distance from its center to
either cut is larger than the margin required for child regularity. -/
theorem center_margin (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi) (s : Bool)
    (hv : CenterLift P n r lo hi v) (hn : Near 3 v u) :
    M < 2 * (bandHeight k s u).val ∨
    (8 * r + 2 < (bandHeight k s u).val ∧ 2 * ((bandHeight k s u).val + (8 * r + 2)) < M) := by
  obtain ⟨z, hz, hc, hm⟩ := hv
  have hd : 8 * (r : ℤ) + 12 < |k - z| := by
    have := h.pivot
    rw [lt_abs]
    rcases hm with hs | ⟨b, hb⟩
    · have := h.solid z hs
      omega
    by_cases he : z = t
    · omega
    have := h.other z b hb he
    omega
  rcases height s hz (h.chart_bound hc hk) hn with hu | hu
  · exact .inl hu
  right
  omega

/-- A protected lift controls the actual flag, including the exclusion at the other cut. -/
theorem near_gap (h : P.LatticeBand n r t lo hi) {f : Flag M}
    (hv : NearProtected P n r lo hi f.1) :
    (bandInterior lo true f ∧ ¬bandHalf hi false f) ∨
    (bandInterior hi false f ∧ ¬bandHalf lo true f) := by
  obtain ⟨w, hw, hn⟩ := hv
  exact ((h.protected_collar hw).box hn).gap

/-- A string with a lift inside the chart cannot be incident at a far seam. -/
theorem string_off_far (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (s : Bool) {f : Flag M} (hf : ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧ InChart M r lo hi z)
    (hn : Near 3 f.1 v) : 2 * (bandHeight k s v).val ≠ M := by
  obtain ⟨z, hz, hc⟩ := hf
  have := height s hz (h.chart_bound hc hk) hn
  omega

end Inventory.Projected.LatticeBand

namespace BoxFrame
open Inventory.Projected.LatticeBand

/-- Local data in one fixed chart. Only the reference term needs support tests. Every
other term can change the string and source only within two tiles of some box center. -/
structure DiagonalModel (p : BoxFrame M) (P : Inventory.Projected) (n r : ℕ)
    (lo hi : ℤ) (xs : List (FeatureLog M)) : Prop where
  regular : ∀ d ∈ p.terms, d.2.Regular r
  separated : ∀ d ∈ p.terms, ∀ v, d.2.Point v ∨ (∃ a, d.2.wall (v, a)) →
    ∀ i, ¬Near 3 (p.boxes.center i) v
  centers : ∀ i, CenterLift P n r lo hi (p.boxes.center i)
  walls : ∀ f, (p.boxes.diagram 0).wall f → NearProtected P n r lo hi f.1
  points : ∀ v, (p.boxes.diagram 0).Point v → NearProtected P n r lo hi v
  sources : ∀ f, (p.boxes.diagram 0).source f ≠ none →
    NearProtected P n r lo hi f.1 ∨ ∃ i, Near 2 (p.boxes.center i) f.1
  strings : ∀ f, (p.boxes.diagram 0).string f ≠ 0 →
    ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧ InChart M r lo hi z
  labels : (p.boxes.diagram 0).Carries xs
  sites : ∀ x ∈ xs, NearProtected P n r lo hi x.site.1

namespace DiagonalModel

private theorem reference (p : BoxFrame M) :
    (p.boxes.productWeight 0, p.boxes.diagram 0) ∈ p.terms :=
  p.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)

theorem parents (z : p.DiagonalModel P n r lo hi xs) : p.BandParents r :=
  bandParents_of_separated z.regular z.separated

variable {d : ℂ × Diagram M}

theorem protected_wall (z : p.DiagonalModel P n r lo hi xs) (hd : d ∈ p.terms)
    (f : Flag M) (hf : d.2.wall f) : NearProtected P n r lo hi f.1 := by
  rw [(p.fixed_of_mem hd).1] at hf
  exact z.walls f hf

theorem protected_point (z : p.DiagonalModel P n r lo hi xs) (hd : d ∈ p.terms)
    (v : Tile M) (hv : d.2.Point v) : NearProtected P n r lo hi v :=
  z.points v (z.parents.points d hd _ (reference p) v hv)

private theorem feature (z : p.DiagonalModel P n r lo hi xs) (hd : d ∈ p.terms)
    (f : Flag M) (hf : d.2.wall f ∨ d.2.source f ≠ none ∨ d.2.Point f.1) :
    ∃ w, CenterLift P n r lo hi w ∧ Near 2 w f.1 := by
  by_cases hb : ∃ i, Near 2 (p.boxes.center i) f.1
  · obtain ⟨i, hi⟩ := hb
    exact ⟨_, z.centers i, hi⟩
  have hp : NearProtected P n r lo hi f.1 := by
    rcases hf with h | h | h
    · exact z.protected_wall hd f h
    · have he := same_away hd (reference p) (f := f) (not_exists.mp hb)
      rw [he.source] at h
      exact (z.sources f h).resolve_right hb
    exact z.protected_point hd f.1 h
  obtain ⟨w, ⟨a, ha, hc, hs⟩, hn⟩ := hp
  exact ⟨w, ⟨a, ha, hc, .inl hs⟩, hn⟩

variable [NeZero M]

/-- The signed chart gives a full collar on every retained feature. -/
theorem clear (z : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (s : Bool) (d) (hd : d ∈ p.terms) : BandClear k s r d.2 := by
  intro f hf hu
  obtain ⟨w, hw, a, b, ha, hb, he⟩ := z.feature hd f hf
  have hn : Near 3 w f.1 := ⟨a, b, by omega, by omega, he⟩
  exact (h.center_margin hk s hw hn).resolve_left (not_lt.mpr hu.2.le)

private theorem same_seam (z : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (s : Bool) {v : Tile M}
    (hv : (bandHeight k s v).val = 0 ∨ 2 * (bandHeight k s v).val = M) (a : Fin 4)
    (hd : d ∈ p.terms) :
    d.2.string (sideAt v a) = (p.boxes.diagram 0).string (sideAt v a) := by
  refine (same_away hd (reference p) (f := sideAt v a) ?_).string
  intro i hi
  have hn : Near 3 (p.boxes.center i) v :=
    near_add hi (near_symm (near_sideAt le_rfl v a))
  have := h.center_margin hk s (z.centers i) hn
  omega

/-- All parent assignments have the same flux at the main seam. At the periodic
seam the reference string is absent, so both fluxes vanish even at distinct corners. -/
theorem flux (z : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (s : Bool) (d) (hd : d ∈ p.terms) (e) (he : e ∈ p.terms) :
    BandFluxMatch k s d.2 e.2 := by
  apply BandFluxMatch.of_seams
  · intro v hv a _
    exact (z.same_seam h hk s (.inl hv) a hd).trans (z.same_seam h hk s (.inl hv) a he).symm
  intro v hv a _
  rw [z.same_seam h hk s (.inr hv) a hd, z.same_seam h hk s (.inr hv) a he]
  have hz : (p.boxes.diagram 0).string (sideAt v a) = 0 := by
    by_contra hs
    exact h.string_off_far hk s (z.strings _ hs) (near_symm (near_sideAt (by decide) v a)) hv
  exact ⟨hz, hz⟩

/-- Both fields of readiness for the actual independently varying exterior boxes. -/
theorem ready (z : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi)
    (hk : k = lo ∨ k = hi) (s : Bool) (ys : List (FeatureLog M)) : p.BandReady k s ys r := by
  refine bandReady_of_clear z.regular (z.clear h hk s) (fun x y ↦ ?_) ys
  obtain ⟨_, hx⟩ := p.exterior_mem k s x
  obtain ⟨_, hy⟩ := p.exterior_mem k s y
  exact z.flux h hk s _ hx _ hy

/-- The lower tags are selected by the actual position of each tag. -/
def lowerTags (lo : ℤ) (xs : List (FeatureLog M)) : List (FeatureLog M) :=
  xs.filter fun x ↦ decide (bandHalf lo true x.site)

/-- The upper tags are the complementary sublist, including multiplicities. -/
def upperTags (lo : ℤ) (xs : List (FeatureLog M)) : List (FeatureLog M) :=
  xs.filter fun x ↦ !decide (bandHalf lo true x.site)

omit [NeZero M] in
theorem split_tags (lo : ℤ) (xs : List (FeatureLog M)) :
    xs.Perm (lowerTags lo xs ++ upperTags lo xs) :=
  (List.filter_append_perm (fun x : FeatureLog M ↦ decide (bandHalf lo true x.site)) xs).symm

/-- Place the two products with their actual walls, charges and common baseline split.
The input gives only parent data and the projected gap at the pivot. -/
def placedBand (z : p.DiagonalModel P n r lo hi xs) (h : P.LatticeBand n r t lo hi) :
    PlacedBand r p.terms (p.bandSide lo true (lowerTags lo xs)).terms
      (p.bandSide hi false (upperTags lo xs)).terms := by
  refine z.parents.placedBand (z.ready h (.inl rfl) true _) (z.ready h (.inr rfl) false _)
    (fun _ hd f hf ↦ h.near_gap (z.protected_wall hd f hf))
    (fun _ hd v hv ↦ h.near_gap (z.protected_point hd v hv)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hw, hb, _⟩ := p.fixed_of_mem hd
    have perm := split_tags lo xs
    refine ⟨fun x hx ↦ ?_, fun f hf ↦ ?_⟩
    · rw [hw]
      exact z.labels.offWall x (perm.mem_iff.mpr hx)
    rw [hw] at hf
    rw [hb, z.labels.base f hf]
    exact (perm.map (fun x ↦ if x.site = f then x.cost else 0)).sum_eq
  · intro x hx
    obtain ⟨hx, hl⟩ := List.mem_filter.mp hx
    have hl' : bandHalf lo true x.site := of_decide_eq_true hl
    have gap := h.near_gap (f := x.site) (z.sites x hx)
    exact ⟨hl', (gap.resolve_right fun hu ↦ hu.2 hl').2⟩
  intro x hx
  obtain ⟨hx, hu⟩ := List.mem_filter.mp hx
  have hu' : ¬bandHalf lo true x.site := by simpa using hu
  have gap := h.near_gap (f := x.site) (z.sites x hx)
  exact ⟨(gap.resolve_left fun hl ↦ hu' hl.1.mem_half).1.mem_half, hu'⟩

open Filter

/-- One mesh threshold for all projected inventories, pivots and torus sizes.
At radius `⌊n * α⌋₊`, the same two rounded cuts give the wall, charge and baseline
laws of the exterior products whenever the parent data fit their chart. -/
theorem eventually_wallBand {α g : ℝ} (ha : 0 < α) (hg : 64 * α < g) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} [NeZero m] (q : BoxFrame m) (Q : Inventory.Projected)
      (ys : List (FeatureLog m)) (a : ℤ) (b : Bool) (lam : ℝ),
      Q.Safe g → ((a : ℝ) / n, b) ∈ Q.copies →
      let l := a - bandRows n g
      let u := a + bandRows n g
      q.DiagonalModel Q n ⌊n * α⌋₊ l u ys →
      WallBand lam ⌊n * α⌋₊ q.terms (q.bandSide l true (lowerTags l ys)).terms
        (q.bandSide u false (upperTags l ys)).terms := by
  filter_upwards [eventually_fine ha hg] with n hn
  intro m inst q Q ys a b lam safe mem l u z
  exact (z.placedBand (safe.latticeBand mem hn.1 hn.2.2.1)).wallBand lam

end DiagonalModel
end BoxFrame
end StatMech.Tiles.Diagram
