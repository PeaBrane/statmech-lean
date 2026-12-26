module

public import StatMech.FK.Tiles.PhysicalTree

/-!
# One physical radius and an integral band width at each mesh

Choose the radius using only a positive lower bound on the gaps. The width in a schedule
records a distance in physical units, so it must be set before constructing the diagonal
products at a given mesh. This leaves the axis entries and the active insertion types
unchanged. The actual descendant rows are computed with the new width.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.AngularFamily.Schedule
open Diagram Diagram.BoxFrame Diagram.Inventory Diagram.Inventory.Projected

variable {J α : Type} {h d M n r : ℕ} {g a : ℝ} {S : Schedule J α h d}
  {B : BoxFrame M} {x : J → ℤ} {A : AxisInventory M}

/-- A single scale for the band and leaf tests, before choosing any of the schedules. -/
structure Scale (n r : ℕ) (g : ℝ) : Prop where
  mesh : 0 < n
  radius : 8 ≤ r
  le_mesh : r ≤ n
  room : 8 * (8 * (r : ℝ) + 16) ≤ n * g

/-- A positive fraction of the mesh denominator, with a uniform lower bound after rounding. -/
theorem eventually_scale (ha : 0 < a) (hle : a ≤ 1) (hg : 64 * a < g) :
    ∀ᶠ n : ℕ in atTop, Scale n ⌊n * a⌋₊ g ∧
      n * (a / 2) ≤ (⌊n * a⌋₊ : ℝ) ∧ (⌊n * a⌋₊ : ℝ) ≤ n * a := by
  filter_upwards [eventually_fine ha hg] with n hn
  obtain ⟨pos, low, room, _⟩ := hn
  have upper := Nat.floor_le (show 0 ≤ n * a by positivity)
  have bound : (⌊n * a⌋₊ : ℝ) ≤ (n : ℝ) :=
    upper.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hle)
  have eight : (8 : ℝ) ≤ (⌊n * a⌋₊ : ℝ) := by exact_mod_cast low
  refine ⟨⟨pos, low, by exact_mod_cast bound, room⟩, ?_, upper⟩
  linarith only [Nat.lt_floor_add_one (n * a), eight]

/-- The coefficient can be chosen below any prescribed positive clearance. -/
theorem exists_scale {δ : ℝ} (hg : 0 < g) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a < δ ∧ a ≤ 1 ∧ 64 * a < g ∧
      ∀ᶠ n : ℕ in atTop, Scale n ⌊n * a⌋₊ g ∧
        n * (a / 2) ≤ (⌊n * a⌋₊ : ℝ) ∧ (⌊n * a⌋₊ : ℝ) ≤ n * a := by
  let a := min 1 (min (δ / 2) (g / 128))
  have pos : 0 < a := by unfold a; positivity
  have small : a ≤ min (δ / 2) (g / 128) := min_le_right _ _
  have cap : a ≤ 1 := min_le_left _ _
  have gap : 64 * a < g := by linarith only [hg, small.trans (min_le_right _ _)]
  exact ⟨a, pos, by linarith only [hδ, small.trans (min_le_left _ _)], cap, gap,
    eventually_scale pos cap gap⟩

/-- The center rows at reachable entries already certify all the grid seeds. -/
theorem Entries.gridSeeds (z : S.Entries B x A n r) : S.family.GridSeeds n := by
  intro p e U reach seed
  obtain ⟨hp, _, init⟩ := S.seed_iff.mp seed
  have eq : p = entry p.1 := Prod.ext rfl (Subtype.ext hp)
  obtain ⟨rows⟩ := (z p.1 U (eq ▸ reach) init).centers
  exact rows.onGrid

namespace Scale

variable (m : Scale n r g) (gap : g ≤ S.gap)
include m gap

theorem fits : 8 * (8 * (r : ℝ) + 16) ≤ n * S.gap :=
  m.room.trans (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n))

theorem width_bounds :
    S.gap / 16 ≤ bandWidth n S.gap ∧ bandWidth n S.gap ≤ S.gap / 8 :=
  bandWidth_bounds m.mesh (by linarith only [m.fits gap, Nat.cast_nonneg (α := ℝ) r])

theorem width_pos : 0 < bandWidth n S.gap := by
  linarith only [(m.width_bounds gap).1, S.pos, S.small]

theorem width_small : bandWidth n S.gap ≤ S.gap / 4 := by
  linarith only [(m.width_bounds gap).2, S.pos, S.small]

/-- Set the width once per mesh. There is no dependence on the torus or the physical paths. -/
def adjust (m : Scale n r g) (S : Schedule J α h d) (gap : g ≤ S.gap) : Schedule J α h d :=
  { S with width := bandWidth n S.gap, pos := m.width_pos gap, small := m.width_small gap }

/-- The choice of a preliminary admissible width cannot affect any corrected products. -/
theorem adjust_eq (w : ℝ) (hw : 0 < w) (hs : w ≤ S.gap / 4) :
    m.adjust { S with width := w, pos := hw, small := hs } gap = m.adjust S gap := rfl

/-- If the schedule already used the rounded width, the whole schedule is recovered. -/
theorem adjust_of_fine {s : ℕ} (f : S.Fine n s) : m.adjust S gap = S := by
  have eq := f.width
  cases S
  dsimp only at eq
  cases eq
  rfl

theorem active {p : Address J α h d} {c : Bool} :
    (m.adjust S gap).family.Active p c ↔ S.family.Active p c :=
  active_changeWidth (F := S.family) _ (m.width_pos gap) (m.width_small gap)

/-- Every safe history retains its ordered insertion labels, including at terminal nodes. -/
theorem live {p : Address J α h d} {e : ℕ} {U : Projected} (live : S.family.Live p e U)
    (safe : U.Safe S.gap) :
    ∃ V, (m.adjust S gap).family.Live p e V ∧ V.Safe S.gap ∧
      V.copies.map Prod.snd = U.copies.map Prod.snd :=
  live.changeWidth safe _ (m.width_pos gap) (m.width_small gap)

/-- The physical terms and price labels at every axis entry are unchanged. -/
theorem entry_eq (B : BoxFrame M) (x : J → ℤ) (A : AxisInventory M) (b : Base J α h) :
    (m.adjust S gap).frame B x A n (entry b) = S.frame B x A n (entry b) ∧
      (m.adjust S gap).labels x A n (entry b) = S.labels x A n (entry b) := by
  rw [frame_entry, frame_entry]
  exact ⟨rfl, rfl⟩

/-- Uniform fineness for any schedule above the gap threshold. -/
theorem fine (grid : S.family.GridSeeds n) : (m.adjust S gap).Fine n r :=
  ⟨grid, rfl, m.mesh, le_trans (by decide : 2 ≤ 8) m.radius, m.fits gap⟩

theorem fine_of_entries (z : S.Entries B x A n r) : (m.adjust S gap).Fine n r :=
  m.fine gap z.gridSeeds

/-- The original entry tests suffice at every active parent of the rounded products. -/
theorem placed [NeZero M] (z : S.Entries B x A n r)
    {p : Address J α h d} {c : Bool} (act : S.family.Active p c) :
    let T := m.adjust S gap
    Nonempty (PlacedBand r (T.frame B x A n p).terms
      (T.frame B x A n (S.family.child p true)).terms
      (T.frame B x A n (S.family.child p false)).terms) := by
  have entries : (m.adjust S gap).Entries B x A n r := z
  exact entries.band (m.fine_of_entries gap z) ((m.active gap).mpr act)

end Scale

/-- A fixed physical width fits all large meshes only in the integral case.
Consecutive denominators force integrality, and vanishing rounding error pins the width. -/
theorem eventually_width_iff (S : Schedule J α h d) :
    (∀ᶠ n : ℕ in atTop, S.width = bandWidth n S.gap) ↔
      S.width = S.gap / 8 ∧ ∃ z : ℤ, S.width = (z : ℝ) := by
  constructor
  · intro h
    obtain ⟨N, rule⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
    have rows (n : ℕ) (hn : N ≤ n) : S.width * n = (bandRows n S.gap : ℝ) :=
      (eq_div_iff (Nat.cast_pos.mpr (rule n hn).2 : (0 : ℝ) < n).ne').mp (rule n hn).1
    constructor
    · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (rule N le_rfl).2
      have upper : S.width ≤ S.gap / 8 := by
        apply le_of_mul_le_mul_right _ hN
        rw [rows N le_rfl, bandRows]
        linarith only [Int.floor_le (N * S.gap / 8)]
      by_contra! ne
      have pos : 0 < S.gap / 8 - S.width := sub_pos.mpr (upper.lt_of_ne ne)
      have large : ∀ᶠ n : ℕ in atTop, 1 / (S.gap / 8 - S.width) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      obtain ⟨n, hn, high⟩ := ((eventually_ge_atTop N).and large).exists
      have low : (n : ℝ) * S.gap / 8 < S.width * n + 1 := by
        rw [rows n hn]
        exact Int.lt_floor_add_one _
      linarith only [low, (div_le_iff₀ pos).mp high]
    · refine ⟨bandRows (N + 1) S.gap - bandRows N S.gap, ?_⟩
      rw [Int.cast_sub, ← rows _ (Nat.le_succ N), ← rows N le_rfl, Nat.cast_succ]
      ring
  · rintro ⟨eq, z, hz⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht : (n : ℝ) * S.gap / 8 = ((z * n : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, ← hz, eq]
      ring
    rw [bandWidth, bandRows, ht, Int.floor_intCast, Int.cast_mul, Int.cast_natCast, ← hz]
    exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne').symm

end StatMech.Tiles.AngularFamily.Schedule
