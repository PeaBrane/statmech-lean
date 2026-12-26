module

public import StatMech.FK.Tiles.BandInterior
public import StatMech.FK.Tiles.GridReadout
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integer diagonals for an extraction band

Round the half-width once per mesh, keeping the same macroscopic lower bound at every
pivot. Work in signed lifts of the diagonal time `y - x` until testing membership in a
torus half. The chart size controls the opposite seams independently of the projected gap.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.Inventory.Projected
open Filter

variable {P : Projected} {g : ℝ} {n r M : ℕ} {t z lo hi : ℤ} {b : Bool}

/-- Number of lattice rows from the pivot to either diagonal. -/
def bandRows (n : ℕ) (g : ℝ) : ℤ := ⌊n * g / 8⌋

/-- A single half-width for all extractions with gap `g` on mesh `1 / n`. -/
def bandWidth (n : ℕ) (g : ℝ) : ℝ := (bandRows n g : ℝ) / n

theorem bandWidth_bounds (hn : 0 < n) (hf : 16 ≤ n * g) :
    g / 16 ≤ bandWidth n g ∧ bandWidth n g ≤ g / 8 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [bandWidth, bandRows, le_div_iff₀ hn', div_le_iff₀ hn']
  constructor <;> linarith [Int.floor_le (n * g / 8), Int.lt_floor_add_one (n * g / 8)]

/-- The radius can grow proportionally to the mesh denominator, with a single
threshold for all branches and torus sizes. -/
theorem eventually_fine {α : ℝ} (ha : 0 < α) (hs : 64 * α < g) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 8 ≤ ⌊n * α⌋₊ ∧
      8 * (8 * (⌊n * α⌋₊ : ℝ) + 16) ≤ n * g ∧
      0 < bandWidth n g ∧ g / 16 ≤ bandWidth n g ∧ bandWidth n g ≤ g / 4 := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / α)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (128 / (g - 64 * α)))]
    with n hn hn₁ hn₂
  have hl : 8 ≤ ⌊n * α⌋₊ := Nat.le_floor (by
    norm_num
    exact (div_le_iff₀ ha).mp hn₁)
  have hu := Nat.floor_le (show 0 ≤ n * α by positivity)
  have hf : 8 * (8 * (⌊n * α⌋₊ : ℝ) + 16) ≤ n * g := by
    linarith only [hu, (div_le_iff₀ (sub_pos.mpr hs)).mp hn₂]
  obtain ⟨h₁, h₂⟩ := bandWidth_bounds (g := g) hn (by
    linarith [Nat.cast_nonneg (α := ℝ) ⌊n * α⌋₊])
  exact ⟨hn, hl, hf, by linarith, h₁, by linarith⟩

/-- Every selected center has a signed integer lift, independent of its label. -/
def OnGrid (P : Projected) (n : ℕ) : Prop :=
  ∀ x ∈ P.copies, ∃ z : ℤ, x.1 = (z : ℝ) / n

theorem Markers.readout_onGrid {ι : Type*} (A : Markers ι) (order : List ι)
    (p : ι → ℤ × ℤ) {S : Set ℝ} :
    (A.readout order (fun i ↦ BoxFrame.intercept n (p i)) S).OnGrid n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨(p i).2 - (p i).1, by simp [BoxFrame.intercept]⟩

/-- Both halves of a norm reflection stay on the same grid. -/
theorem OnGrid.child (h : P.OnGrid n) (lower : Bool) {q : ℝ} (hq : q = (t : ℝ) / n) :
    (P.child lower q).OnGrid n := by
  have keep : ∀ x ∈ P.retained lower q, ∃ z : ℤ, x.1 = (z : ℝ) / n :=
    fun x hx ↦ h x (List.mem_filter.mp hx).1
  have flip : ∀ x ∈ reflected q (P.retained lower q), ∃ z : ℤ, x.1 = (z : ℝ) / n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz⟩ := keep y (List.mem_reverse.mp hy)
    refine ⟨2 * t - z, ?_⟩
    change 2 * q - y.1 = _
    rw [hq, hz]
    push_cast
    ring
  intro x hx
  simp only [Projected.child] at hx
  split at hx
  · exact (List.mem_append.mp hx).elim (keep x) (flip x)
  · exact (List.mem_append.mp hx).elim (flip x) (keep x)

/-- The protected set can contain continuous wall intervals. When it consists only of
grid levels, the preimage in either child also consists only of grid levels. -/
theorem child_solid_onGrid (lower : Bool) {q : ℝ} (hq : q = (t : ℝ) / n)
    (h : ∀ s ∈ P.solid, ∃ z : ℤ, s = (z : ℝ) / n) :
    ∀ s ∈ (P.child lower q).solid, ∃ z : ℤ, s = (z : ℝ) / n := by
  intro s hs
  obtain ⟨z, hz⟩ := h (project lower q s) hs
  have cases : project lower q s = s ∨ project lower q s = 2 * q - s := by
    unfold project
    split
    · exact min_choice _ _
    · exact max_choice _ _
  rcases cases with he | he
  · exact ⟨z, he.symm.trans hz⟩
  refine ⟨2 * t - z, ?_⟩
  rw [he, hq] at hz
  push_cast
  rw [sub_div, mul_div_assoc, ← hz]
  ring

/-- Signed distances to the cut lines. The extra rows allow a radius-two stencil box
and a further neighborhood of radius `4 * r + 2` around each of its tiles. -/
structure LatticeBand (P : Projected) (n r : ℕ) (t lo hi : ℤ) : Prop where
  pivot : 8 * (r : ℤ) + 12 < t - lo ∧ 8 * (r : ℤ) + 12 < hi - t
  solid : ∀ z : ℤ, (z : ℝ) / n ∈ P.solid →
    8 * (r : ℤ) + 12 < lo - z ∨ 8 * (r : ℤ) + 12 < z - hi
  other : ∀ (z : ℤ) (b : Bool), ((z : ℝ) / n, b) ∈ P.copies → z ≠ t →
    8 * (r : ℤ) + 12 < lo - z ∨ 8 * (r : ℤ) + 12 < z - hi

/-- A clear strip at an arbitrary selected lattice pivot. -/
theorem Safe.latticeBand (h : P.Safe g) (hp : ((t : ℝ) / n, b) ∈ P.copies)
    (hn : 0 < n) (hf : 8 * (8 * (r : ℝ) + 16) ≤ n * g) :
    P.LatticeBand n r t (t - bandRows n g) (t + bandRows n g) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 8 * (r : ℤ) + 16 ≤ bandRows n g := by
    rw [bandRows, Int.le_floor]
    push_cast
    linarith
  have away (z : ℤ) (hz : g / 4 < |(t : ℝ) / n - (z : ℝ) / n|) :
      8 * (r : ℤ) + 12 < t - bandRows n g - z ∨
      8 * (r : ℤ) + 12 < z - (t + bandRows n g) := by
    rw [← sub_div, abs_div, abs_of_pos hn', lt_div_iff₀ hn'] at hz
    have hu : (bandRows n g : ℝ) ≤ n * g / 8 := Int.floor_le _
    have hd : 2 * bandRows n g < |t - z| := by
      have hd' : 2 * (bandRows n g : ℝ) < |(t : ℝ) - z| := by linarith
      exact_mod_cast hd'
    rcases lt_abs.mp hd with hlt | hlt <;> omega
  refine ⟨by omega, fun z hz ↦ away z (h.clear _ hp _ hz), ?_⟩
  intro z b' hz hne
  apply away
  obtain ⟨xs, ys, hs⟩ := List.mem_iff_append.mp hp
  have hg := h.gap
  rw [hs, List.pairwise_append, List.pairwise_cons] at hg
  rw [hs, List.mem_append, List.mem_cons] at hz
  rcases hz with hx | he | hy
  · have hx' := hg.2.2 _ hx _ List.mem_cons_self
    dsimp at hx'
    exact lt_abs.mpr (.inl (by linarith [h.pos]))
  · have he' : (z : ℝ) / n = (t : ℝ) / n := congrArg Prod.fst he
    have : (z : ℝ) = t := (div_left_inj₀ hn'.ne').mp he'
    exact (hne (by exact_mod_cast this)).elim
  · have hy' := hg.2.1.1 _ hy
    dsimp at hy'
    exact lt_abs.mpr (.inr (by linarith [h.pos]))

/-- At any split of an ordered grid inventory, the exact intercepts produce safe
grid inventories on both sides with the original gap and the same mesh. -/
theorem Safe.lattice_children (h : P.Safe g) (grid : P.OnGrid n)
    {xs ys : List (ℝ × Bool)} {c : ℝ × Bool} (hs : P.copies = xs ++ c :: ys)
    (hn : 0 < n) (hf : 8 * (8 * (r : ℝ) + 16) ≤ n * g) :
    ∃ t : ℤ, c.1 = (t : ℝ) / n ∧
      c.1 - bandWidth n g = ((t - bandRows n g : ℤ) : ℝ) / n ∧
      c.1 + bandWidth n g = ((t + bandRows n g : ℤ) : ℝ) / n ∧
      P.LatticeBand n r t (t - bandRows n g) (t + bandRows n g) ∧
      (P.child true (c.1 - bandWidth n g)).Safe g ∧
      (P.child false (c.1 + bandWidth n g)).Safe g ∧
      (P.child true (c.1 - bandWidth n g)).OnGrid n ∧
      (P.child false (c.1 + bandWidth n g)).OnGrid n := by
  have hc : c ∈ P.copies := by simp [hs]
  obtain ⟨t, ht⟩ := grid c hc
  have el : c.1 - bandWidth n g = ((t - bandRows n g : ℤ) : ℝ) / n := by
    rw [ht, bandWidth, Int.cast_sub, sub_div]
  have er : c.1 + bandWidth n g = ((t + bandRows n g : ℤ) : ℝ) / n := by
    rw [ht, bandWidth, Int.cast_add, add_div]
  obtain ⟨hl, hu⟩ := bandWidth_bounds (g := g) hn (by linarith [Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨sl, sr, _⟩ := h.children hs (w := bandWidth n g)
    (by linarith [h.pos]) (by linarith [h.pos])
  exact ⟨t, ht, el, er, h.latticeBand (b := c.2) (by rwa [← ht, Prod.mk.eta]) hn hf,
    sl, sr, grid.child true el, grid.child false er⟩

namespace LatticeBand

/-- Room between a lifted level and both opposite seams, with the same allowance for
neighborhoods as in `LatticeBand`. There is no restriction on the sign of the lift. -/
def InChart (M r : ℕ) (lo hi z : ℤ) : Prop :=
  2 * (hi - z + 8 * (r : ℤ) + 12) < (M : ℤ) ∧ 2 * (z - lo + 8 * (r : ℤ) + 12) < (M : ℤ)

/-- One period bound works for every pivot, diagonal and feature in a bounded chart. -/
theorem InChart.of_bounds {B : ℤ} (hl : -B ≤ lo) (hu : hi ≤ B) (hz : |z| ≤ B)
    (hM : 2 * (2 * B + 8 * (r : ℤ) + 12) < (M : ℤ)) : InChart M r lo hi z := by
  rw [abs_le] at hz
  unfold InChart
  omega

/-- A physical tile whose signed time belongs to the protected set, in this chart. -/
def ProtectedLift (P : Projected) (n r : ℕ) (lo hi : ℤ) (v : Tile M) : Prop :=
  ∃ z : ℤ, (z : ZMod M) = v.2 - v.1 ∧ InChart M r lo hi z ∧ (z : ℝ) / n ∈ P.solid

variable [NeZero M] {v : Tile M} {R : ℕ}

/-- A single exterior side for an entire neighborhood. The other half is explicitly
excluded, including near the far seam of the torus. -/
def Exterior (R : ℕ) (lo hi : ℤ) (v : Tile M) : Prop :=
  (∀ f : Flag M, Near R v f.1 → bandInterior lo true f ∧ ¬bandHalf hi false f) ∨
  (∀ f : Flag M, Near R v f.1 → bandInterior hi false f ∧ ¬bandHalf lo true f)

private theorem side_collar {k : ℤ} (s : Bool) (hz : (z : ZMod M) = v.2 - v.1)
    (hd : 2 * (R : ℤ) + 2 < if s then k - z else z - k)
    (hm : 2 * ((if s then k - z else z - k) + 2 * (R : ℤ) + 2) < (M : ℤ))
    (f : Flag M) (hn : Near R v f.1) :
    bandInterior k s f ∧ ¬bandHalf k (!s) f := by
  obtain ⟨a, b, ha, hb, hab⟩ := hn
  rw [abs_le] at ha hb
  let d := if s then k - z + a - b else z - k + b - a
  have hd' : 2 < d ∧ 2 * (d + 2) < (M : ℤ) := by
    unfold d
    split_ifs at * <;> omega
  have eq : bandHeight k s f.1 = (d : ZMod M) := by
    rw [hab]
    cases s <;> simp [bandHeight, move, d, hz] <;> ring
  have neg : bandHeight k (!s) f.1 = -(d : ZMod M) := by
    rw [← eq]
    cases s <;> simp [bandHeight]
  have val : ((d : ZMod M).val : ℤ) = d := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold bandInterior bandHalf
  rw [eq, neg, ZMod.neg_val, ite_eq_right (ZMod.val_pos.mp (by omega))]
  omega

/-- Convert signed clearance to a periodic half test. Radius zero gives the test for
any single flag, with exactly the two-row margin of `WallGap.of_lifts`. -/
theorem exterior_of_lift (hz : (z : ZMod M) = v.2 - v.1) (hl : lo ≤ hi)
    (hd : 2 * (R : ℤ) + 2 < lo - z ∨ 2 * (R : ℤ) + 2 < z - hi)
    (hm : 2 * (hi - z + 2 * (R : ℤ) + 2) < (M : ℤ))
    (hm' : 2 * (z - lo + 2 * (R : ℤ) + 2) < (M : ℤ)) : Exterior R lo hi v := by
  rcases hd with hd | hd
  · left
    intro f hf
    exact ⟨(side_collar (k := lo) true hz hd (by simp; omega) f hf).1,
      (side_collar (k := hi) true hz (by simp; omega) hm f hf).2⟩
  right
  intro f hf
  exact ⟨(side_collar (k := hi) false hz hd (by simp; omega) f hf).1,
    (side_collar (k := lo) false hz (by simp; omega) hm' f hf).2⟩

omit [NeZero M] in
theorem Exterior.gap {f : Flag M} (h : Exterior R lo hi f.1) :
    (bandInterior lo true f ∧ ¬bandHalf hi false f) ∨
      (bandInterior hi false f ∧ ¬bandHalf lo true f) := by
  have hn : Near R f.1 f.1 := ⟨0, 0, by simp, by simp, by simp [move]⟩
  exact h.imp (fun hl ↦ hl f hn) (fun hr ↦ hr f hn)

omit [NeZero M] in
/-- A two-step source displacement still leaves the full separation radius. -/
theorem Exterior.box {u : Tile M} (h : Exterior (4 * r + 4) lo hi v) (hu : Near 2 v u) :
    Exterior (4 * r + 2) lo hi u := by
  have sub {w} (hw : Near (4 * r + 2) u w) : Near (4 * r + 4) v w := by
    rw [show 4 * r + 4 = 2 + (4 * r + 2) by omega]
    exact near_add hu hw
  exact h.imp (fun hl f hf ↦ hl f (sub hf)) (fun hr f hf ↦ hr f (sub hf))

private theorem exterior (h : P.LatticeBand n r t lo hi) (hz : (z : ZMod M) = v.2 - v.1)
    (hc : InChart M r lo hi z)
    (hd : 8 * (r : ℤ) + 12 < lo - z ∨ 8 * (r : ℤ) + 12 < z - hi) :
    Exterior (4 * r + 4) lo hi v := by
  have hp := h.pivot
  unfold InChart at hc
  apply exterior_of_lift hz <;> omega

/-- Every protected wall, point, or unselected center has a full exterior collar. -/
theorem protected_collar (h : P.LatticeBand n r t lo hi)
    (hv : ProtectedLift P n r lo hi v) : Exterior (4 * r + 4) lo hi v := by
  obtain ⟨z, hz, hc, hs⟩ := hv
  exact h.exterior hz hc (h.solid z hs)

/-- All other selected boxes (including their two-step support) stay to one side. -/
theorem other_collar (h : P.LatticeBand n r t lo hi) (hz : (z : ZMod M) = v.2 - v.1)
    (hc : InChart M r lo hi z) (hx : ((z : ℝ) / n, b) ∈ P.copies) (hne : z ≠ t) :
    Exterior (4 * r + 4) lo hi v :=
  h.exterior hz hc (h.other z b hx hne)

/-- The pivot neighborhood stays inside the removed band, away from both exterior halves. -/
theorem pivot_collar (h : P.LatticeBand n r t lo hi) (hz : (t : ZMod M) = v.2 - v.1)
    (hc : InChart M r lo hi t) (f : Flag M) (hf : Near (4 * r + 4) v f.1) :
    (bandInterior lo false f ∧ ¬bandHalf lo true f) ∧
    (bandInterior hi true f ∧ ¬bandHalf hi false f) := by
  have hp := h.pivot
  unfold InChart at hc
  exact ⟨side_collar (k := lo) false hz (by simp; omega) (by simp; omega) f hf,
    side_collar (k := hi) true hz (by simp; omega) (by simp; omega) f hf⟩

/-- Wall clearance in the two actual torus halves. -/
theorem wallGap (h : P.LatticeBand n r t lo hi) {D : Diagram M}
    (hw : ∀ f, D.wall f → ProtectedLift P n r lo hi f.1) : D.WallGap lo hi :=
  fun f hf ↦ (h.protected_collar (hw f hf)).gap

/-- The corresponding clearance for the point field of `PlacedBand`. -/
theorem pointGap (h : P.LatticeBand n r t lo hi) {D : Diagram M}
    (hp : ∀ v, D.Point v → ProtectedLift P n r lo hi v) :
    ∀ v, D.Point v →
      (bandInterior lo true (v, 0) ∧ ¬bandHalf hi false (v, 0)) ∨
      (bandInterior hi false (v, 0) ∧ ¬bandHalf lo true (v, 0)) :=
  fun v hv ↦ (h.protected_collar (hp v hv)).gap

/-- One split of all feature labels, including repeated labels at the same site,
preserves the baseline of every parent term carrying this list. -/
theorem partition (h : P.LatticeBand n r t lo hi) {xs : List (FeatureLog M)}
    (hs : ∀ x ∈ xs, ProtectedLift P n r lo hi x.site.1) :
    ∃ ys zs, xs.Perm (ys ++ zs) ∧
      (∀ D : Diagram M, D.Carries xs → D.Carries (ys ++ zs)) ∧
      (∀ x ∈ ys, bandHalf lo true x.site ∧ ¬bandHalf hi false x.site) ∧
      (∀ x ∈ zs, bandHalf hi false x.site ∧ ¬bandHalf lo true x.site) := by
  classical
  let p := fun x : FeatureLog M ↦ decide (bandHalf lo true x.site)
  have perm := (List.filter_append_perm p xs).symm
  refine ⟨_, _, perm, ?_, ?_, ?_⟩
  · intro D hd
    refine ⟨fun x hx ↦ hd.offWall x (perm.mem_iff.mpr hx), fun f hf ↦ ?_⟩
    rw [hd.base f hf]
    exact (perm.map (fun x ↦ if x.site = f then x.cost else 0)).sum_eq
  · intro x hx
    obtain ⟨hx, hl⟩ := List.mem_filter.mp hx
    have hl' : bandHalf lo true x.site := of_decide_eq_true hl
    have gap := (h.protected_collar (hs x hx)).gap (f := x.site)
    exact ⟨hl', (gap.resolve_right fun he ↦ he.2 hl').2⟩
  intro x hx
  obtain ⟨hx, hr⟩ := List.mem_filter.mp hx
  have hr' : ¬bandHalf lo true x.site := by simpa [p] using hr
  have gap := (h.protected_collar (hs x hx)).gap (f := x.site)
  exact ⟨(gap.resolve_left fun he ↦ hr' he.1.mem_half).1.mem_half, hr'⟩

end LatticeBand
end StatMech.Tiles.Diagram.Inventory.Projected
