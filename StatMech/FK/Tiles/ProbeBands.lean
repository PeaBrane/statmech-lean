module

public import StatMech.FK.Tiles.SlabSchedule
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Primary gaps for a compact set of probe pairs

A common height works for both markers and all boxes. Its double divides the wall spacing,
and it is small enough to use rightward cuts even for probes close to a wall on the left.
The anchors are chosen before the primary gap radius. Separation of distinct anchors is
required only after choosing the finite cover.
-/

@[expose] public section
noncomputable section

open Filter Metric Topology

namespace StatMech.Tiles

/-- Two markers in tile coordinates, indexed as in the slab plan. -/
abbrev ProbePair := Bool → ℝ × ℝ

/-- A finite cover by open boxes of radius `H / 8`. Each center gives two anchor heights.
The clearance bounds at the centers also allow displacements in the closed double boxes. -/
structure ProbeBands (K : Set ProbePair) (levels walls : Finset ℝ) (X G : ℝ) where
  H : ℝ
  pos : 0 < H
  period : ∃ n : ℕ, 0 < n ∧ G = n * (2 * H)
  grid : ∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * H)
  centers : Finset ProbePair
  inside : (centers : Set ProbePair) ⊆ K
  cover : ∀ p ∈ K, ∃ a ∈ centers, dist p a < H / 8
  apart : ∀ a ∈ centers, 4 * H < |(a false).2 - (a true).2|
  rows : ∀ a ∈ centers, ∀ i, ∀ y ∈ levels, 4 * H < |(a i).2 - y|
  columns : ∀ a ∈ centers, ∀ i, ∀ x ∈ walls, 4 * H < |(a i).1 - x|

namespace ProbeBands

variable {K : Set ProbePair} {levels walls : Finset ℝ} {X G : ℝ}

private theorem small_gap (hK : IsCompact K) {f g : ProbePair → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ p ∈ K, f p ≠ g p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ K, r < |f p - g p| := by
  obtain ⟨d, hd, h⟩ := hK.exists_forall_le' (hf.sub hg).abs.continuousOn
    (fun p hp ↦ abs_pos.mpr (sub_ne_zero.mpr (hne p hp)))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < d :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  exact hsmall.mono fun _ hr p hp ↦ hr.trans_le (h p hp)

/-- Choose all the boxes and a common half-period simultaneously. This step does not need
the additional diagonal exclusion used to separate reflected copies. -/
theorem exists_probe_bands (hK : IsCompact K) (hG : 0 < G)
    (hw : ∀ x ∈ walls, ∃ j : ℤ, x = X + j * G)
    (hd : ∀ p ∈ K, (p false).2 ≠ (p true).2)
    (hy : ∀ p ∈ K, ∀ i, (p i).2 ∉ levels)
    (hx : ∀ p ∈ K, ∀ i, (p i).1 ∉ walls) :
    Nonempty (ProbeBands K levels walls X G) := by
  classical
  have hrow : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ y ∈ levels, ∀ p ∈ K, r < |(p i).2 - y| :=
    eventually_all.mpr fun i ↦ levels.eventually_all.mpr fun y hy' ↦
      small_gap hK (continuous_apply i).snd continuous_const
        (fun p hp e ↦ hy p hp i (e.symm ▸ hy'))
  have hcol : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ walls, ∀ p ∈ K, r < |(p i).1 - x| :=
    eventually_all.mpr fun i ↦ walls.eventually_all.mpr fun x hx' ↦
      small_gap hK (continuous_apply i).fst continuous_const
        (fun p hp e ↦ hx p hp i (e.symm ▸ hx'))
  have hpair := small_gap hK (continuous_apply false).snd (continuous_apply true).snd hd
  obtain ⟨d, hd₀, hd₁, hd₂, hd₃⟩ :=
    (eventually_mem_nhdsWithin.and (hpair.and (hrow.and hcol))).exists
  change 0 < d at hd₀
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * G / d)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let H := G / n / 2
  have hH : 0 < H := by unfold H; positivity
  have hper : G = n * (2 * H) := by
    unfold H
    rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ hn'.ne']
  have hsmall : 4 * H < d := by
    have h : G / n < d / 2 := (div_lt_iff₀ hn').mpr (by
      linarith only [(div_lt_iff₀ hd₀).mp hn])
    unfold H
    linarith
  obtain ⟨C, hC, hc⟩ := hK.elim_nhds_subcover (fun a ↦ ball a (H / 8))
    (fun _ _ ↦ ball_mem_nhds _ (by positivity))
  refine ⟨⟨H, hH, ⟨n, by exact_mod_cast hn', hper⟩, ?_, C, hC, ?_,
    fun a ha ↦ hsmall.trans (hd₁ a (hC a ha)),
    fun a ha i y hy' ↦ hsmall.trans (hd₂ i y hy' a (hC a ha)),
    fun a ha i x hx' ↦ hsmall.trans (hd₃ i x hx' a (hC a ha))⟩⟩
  · intro x h
    obtain ⟨j, hj⟩ := hw x h
    refine ⟨j * n, ?_⟩
    rw [hj, hper, Int.cast_mul, Int.cast_natCast, mul_assoc]
  · intro p hp
    obtain ⟨a, ha, hpa⟩ := Set.mem_iUnion₂.mp (hc hp)
    exact ⟨a, ha, mem_ball.mp hpa⟩

variable (P : ProbeBands K levels walls X G) {a p : ProbePair}

/-- A box with a further `H / 8` allowance for perturbing both probes. -/
theorem cover_with_slack {p : ProbePair} (hp : p ∈ K) :
    ∃ a ∈ P.centers, ∀ q, dist q p ≤ P.H / 8 → dist q a ≤ P.H / 4 := by
  obtain ⟨a, ha, hpa⟩ := P.cover p hp
  exact ⟨a, ha, fun q hq ↦ (dist_triangle q p a).trans (by linarith)⟩

/-- The closed horizontal band about the anchor, fixed throughout the box. -/
def band (a : ProbePair) (i : Bool) : Set ℝ :=
  Set.Icc ((a i).2 - P.H) ((a i).2 + P.H)

/-- Lower endpoint of a marker cell, with the marker and anchor symmetrically placed. -/
def lower (a p : ProbePair) (i : Bool) : ℝ :=
  ((p i).2 + (a i).2 - P.H) / 2

private theorem coord_bounds (hp : dist p a ≤ P.H / 4) (i : Bool) :
    |(p i).1 - (a i).1| ≤ P.H / 4 ∧ |(p i).2 - (a i).2| ≤ P.H / 4 := by
  have h := (dist_le_pi_dist p a i).trans hp
  rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h

/-- Both the marker and the opening center have a strict margin inside the same cell. -/
theorem interior (hp : dist p a ≤ P.H / 4) (i : Bool) :
    let l := P.lower a p i
    (p i).2 ∈ Set.Ioo (l + P.H / 4) (l + P.H - P.H / 4) ∧
    (a i).2 ∈ Set.Ioo (l + P.H / 4) (l + P.H - P.H / 4) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (P.coord_bounds hp i).2
  simp only [lower, Set.mem_Ioo]
  constructor <;> constructor <;> linarith only [h₁, h₂, P.pos]

/-- Even an enlarged marker cell lies in its fixed horizontal band. -/
theorem enlarged_subset (hp : dist p a ≤ P.H / 4) (i : Bool) {δ : ℝ} (hδ : δ ≤ P.H / 8) :
    Set.Icc (P.lower a p i - δ) (P.lower a p i + P.H + δ) ⊆ P.band a i := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (P.coord_bounds hp i).2
  rintro z ⟨hz, hz'⟩
  unfold lower at hz hz'
  constructor <;> linarith only [h₁, h₂, hδ, hz, hz', P.pos]

/-- The two fixed bands are disjoint, including their endpoints. -/
theorem disjoint (ha : a ∈ P.centers) : Disjoint (P.band a false) (P.band a true) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hl, hr⟩ ⟨hl', hr'⟩
  apply (P.apart a ha).not_ge
  rw [abs_le]
  constructor <;> linarith only [hl, hr, hl', hr', P.pos]

/-- The two actual marker cells remain disjoint after enlargement by the common slack. -/
theorem cells_disjoint (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4)
    {δ : ℝ} (hδ : δ ≤ P.H / 8) :
    Disjoint (Set.Icc (P.lower a p false - δ) (P.lower a p false + P.H + δ))
      (Set.Icc (P.lower a p true - δ) (P.lower a p true + P.H + δ)) :=
  (P.disjoint ha).mono (P.enlarged_subset hp false hδ) (P.enlarged_subset hp true hδ)

/-- No protected level lies even within three cell heights of the band. -/
theorem protected_gap (ha : a ∈ P.centers) {i : Bool} {z y : ℝ} (hz : z ∈ P.band a i)
    (hy : y ∈ levels) : 3 * P.H < |z - y| := by
  have hu : |(a i).2 - z| ≤ P.H := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  linarith only [P.rows a ha i y hy, hu, abs_sub_le (a i).2 z y, P.pos]

/-- All primary heights, identifying duplicates even across different boxes. -/
def anchors : Finset ℝ :=
  (P.centers ×ˢ (Finset.univ : Finset Bool)).image fun b ↦ (b.1 b.2).2

theorem mem_anchors (ha : a ∈ P.centers) (i : Bool) : (a i).2 ∈ P.anchors :=
  Finset.mem_image.mpr ⟨(a, i), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩

/-- After fixing the finite cover, choose an upper bound for the primary radius.
Distinct heights leave a gap of more than twice this bound between the closed holes. -/
theorem small_radii :
    ∃ r > 0, r ≤ P.H / 8 ∧ ∀ y ∈ P.anchors, ∀ z ∈ P.anchors, y ≠ z → 4 * r < |y - z| := by
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < P.H / 8 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos P.pos (by norm_num)))
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ y ∈ P.anchors, ∀ z ∈ P.anchors, y ≠ z → 4 * r < |y - z| := by
    refine P.anchors.eventually_all.mpr fun y _ ↦ P.anchors.eventually_all.mpr fun z _ ↦ ?_
    by_cases hyz : y = z
    · exact Eventually.of_forall fun _ hn ↦ (hn hyz).elim
    have hl : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hyz)
    have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < |y - z| / 4 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
    exact h'.mono fun r hr _ ↦ by linarith
  obtain ⟨r, hr, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and (hs.and h)).exists
  exact ⟨r, hr, h₁.le, h₂⟩

/-- Any vertical wall segment crossing the band with protected endpoint heights contains
the entire closed opening strictly in its interior, with a margin at both ends. -/
theorem crossing (ha : a ∈ P.centers) {i : Bool} {u v g : ℝ}
    (hu : u ∈ levels) (hv : v ∈ levels) (hit : (Set.Icc u v ∩ P.band a i).Nonempty)
    (hg : g ≤ P.H / 8) :
    Set.Icc ((a i).2 - g) ((a i).2 + g) ⊆ Set.Ioo (u + P.H) (v - P.H) := by
  obtain ⟨z, ⟨huz, hzv⟩, hz⟩ := hit
  have hl := P.protected_gap ha hz hu
  have hr := P.protected_gap ha hz hv
  rw [abs_of_nonneg (sub_nonneg.mpr huz)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hzv)] at hr
  rintro t ⟨ht, ht'⟩
  constructor <;> linarith only [hl, hr, hz.1, hz.2, hg, ht, ht', P.pos]

/-- Primary opening centers on the vertical segment from height `u` to height `v`. -/
def openings (u v : ℝ) : Finset ℝ :=
  P.anchors.filter fun y ↦ u < y ∧ y < v

/-- A crossing segment carries the prescribed opening even when the point witnessing
the crossing is not the anchor. -/
theorem mem_openings (ha : a ∈ P.centers) {i : Bool} {u v : ℝ}
    (hu : u ∈ levels) (hv : v ∈ levels) (hit : (Set.Icc u v ∩ P.band a i).Nonempty) :
    (a i).2 ∈ P.openings u v := by
  have h := P.crossing ha hu hv hit (g := 0) (by linarith [P.pos])
  have h' := h (show (a i).2 ∈ Set.Icc ((a i).2 - 0) ((a i).2 + 0) by simp)
  exact Finset.mem_filter.mpr ⟨P.mem_anchors ha i, by linarith [h'.1, P.pos],
    by linarith [h'.2, P.pos]⟩

/-- The whole closed opening is separated from every protected height. -/
theorem opening_clear {u v Y z g : ℝ} (hY : Y ∈ P.openings u v)
    (hg : g ≤ P.H / 8) (hz : |z - Y| ≤ g) (y : ℝ) (hy : y ∈ levels) :
    3 * P.H < |z - y| := by
  obtain ⟨⟨a, i⟩, h, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hY).1
  apply P.protected_gap (Finset.mem_product.mp h).1 (i := i) _ hy
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  constructor <;> linarith only [hl, hr, hg, P.pos]

/-- An upper bound on the remaining ideal solids. Horizontal pieces and protected
points have protected height. Vertical segments have protected endpoints, and each
opening removes its open interval. Further removals are allowed. -/
def Remaining (g x z : ℝ) : Prop :=
  z ∈ levels ∨ x ∈ walls ∧ ∃ u ∈ levels, ∃ v ∈ levels,
    z ∈ Set.Icc u v ∧ ∀ Y ∈ P.openings u v, g ≤ |z - Y|

/-- The solid test for clear slabs follows from left support and the primary openings.
The schedule radius can be used for `δ` by its slack bound. -/
theorem solid_condition (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) (i : Bool)
    {δ L B g : ℝ} (hδ : δ ≤ P.H / 8) (hL : (p i).1 - B ≤ L) {solid : ℝ → ℝ → Prop}
    (hs : ∀ x z, solid x z → L ≤ x ∧ P.Remaining g x z) :
    ∀ x z, solid x z → (p i).1 - B ≤ x ∧
      (z ∈ Set.Icc (P.lower a p i - δ) (P.lower a p i + P.H + δ) →
        x ∈ walls ∧ g ≤ |z - (a i).2|) := by
  intro x z hx
  obtain ⟨hu, h⟩ := hs x z hx
  refine ⟨hL.trans hu, fun hz ↦ ?_⟩
  have hb := P.enlarged_subset hp i hδ hz
  rcases h with hl | ⟨hw, u, hu, v, hv, ht, hrest⟩
  · have hbad := P.protected_gap ha hb hl
    rw [sub_self, abs_zero] at hbad
    linarith [P.pos]
  exact ⟨hw, hrest _ (P.mem_openings ha hu hv ⟨z, ht, hb⟩)⟩

/-- The common wall-free interval needed for rightward cuts, for either marker. -/
theorem wall_free (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) (i : Bool) :
    ∀ x ∈ walls, x ∉ Set.Icc ((p i).1 - P.H - P.H / 8) ((p i).1 + P.H + P.H / 8) := by
  rintro x hx ⟨hl, hr⟩
  apply (P.columns a ha i x hx).not_ge
  obtain ⟨h₁, h₂⟩ := abs_le.mp (P.coord_bounds hp i).1
  rw [abs_le]
  constructor <;> linarith only [hl, hr, h₁, h₂, P.pos]

/-- A common left support allowance for diagrams supported in `x ≥ L`. -/
theorem support_bound (L : ℝ) :
    ∃ B ≥ 0, ∀ a ∈ P.centers, ∀ p, dist p a ≤ P.H / 4 → ∀ i, (p i).1 - B ≤ L := by
  have h : ∀ᶠ B in atTop, ∀ a ∈ P.centers, ∀ i, (a i).1 + P.H / 4 - L ≤ B :=
    P.centers.eventually_all.mpr fun a _ ↦ eventually_all.mpr fun i ↦ eventually_ge_atTop _
  obtain ⟨B, hB, hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and h).exists
  refine ⟨B, hB, fun a ha p hp i ↦ ?_⟩
  linarith only [hu a ha i, (abs_le.mp (P.coord_bounds hp i).1).2]

/-- Use half the opening radius for the successful residues. The remaining half is
available for the displacement errors of the slab estimate. -/
def cell {B g : ℝ} (hB : 0 ≤ B) (hg : 0 < g) : SlabCell where
  H := P.H
  right := P.H
  B := B
  width := g / 2
  gap := g
  slack := P.H / 8
  height_pos := P.pos
  right_pos := P.pos
  support := hB
  width_pos := half_pos hg
  fits := half_lt_self hg
  slack_pos := div_pos P.pos (by norm_num)

variable {α : Type*} {f₁ f₂ : α → Bool} {w : List α} {ρ c₀ η B g : ℝ}

/-- The slab plan selected for these data works everywhere in the enlarged boxes. -/
theorem clear (hB : 0 ≤ B) (hg : 0 < g)
    (S : SlabPlan f₁ f₂ w ρ c₀ η (fun _ ↦ P.cell hB hg))
    (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) (i : Bool) :
    ClearSlabs (p i).1 X P.H B (g / 2) g (S.schedule i).δ
      ((S.schedule i).cuts (p i).1 X) S.k (walls : Set ℝ) :=
  S.clear i (p i).1 X walls P.grid (P.wall_free ha hp i)

end ProbeBands
end StatMech.Tiles
