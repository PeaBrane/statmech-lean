module

public import StatMech.FK.Tiles.RowRoom

/-!
# Protected rows in the two exterior products

The half test is made at the actual flag, which can lie two tiles from its protected
witness. The witness lies on the same side in signed coordinates. Both the original
and the reflected witness then project to the same parent level. The period threshold
for the centers also works for the union of their rows with the protected rows.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram

open Inventory Inventory.Projected

variable {M n r w d : ℕ} {P : Projected} {z t lo hi k : ℤ} {s : Bool}

namespace Inventory.Projected

/-- A signed lattice row occupied either by a protected level or by a selected center. -/
def GridRow (P : Projected) (n : ℕ) (z : ℤ) : Prop :=
  (z : ℝ) / n ∈ P.solid ∨ ∃ b, ((z : ℝ) / n, b) ∈ P.copies

/-- A common bound for these rows and room for the remaining diagonal cuts. -/
def GridRoom (P : Projected) (n M r w d : ℕ) : Prop :=
  BoxFrame.RowRoom M r w d (fun z : {u // P.GridRow n u} ↦ z.val)

/-- At fixed mesh, bounded real intercepts give a period threshold independent of the
inventory. Neither the protected set nor the set of admissible inventories has to be finite. -/
theorem eventually_gridRoom (hn : 0 < n) (B : ℝ) (r w d : ℕ) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ P : Projected, (∀ x ∈ P.solid, |x| ≤ B) →
      (∀ x ∈ P.copies, |x.1| ≤ B) → P.GridRoom n M r w d := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (B * n)
  filter_upwards [Filter.eventually_gt_atTop (BoxFrame.rowThreshold r w d J)] with M hM
  intro P hs hc
  refine ⟨J, ?_, hM⟩
  rintro ⟨z, hz⟩
  have h : |(z : ℝ) / n| ≤ B := by
    rcases hz with h | ⟨b, h⟩
    · exact hs _ h
    exact hc _ h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn'] at h
  change |z| ≤ (J : ℤ)
  exact_mod_cast h.trans hJ

/-- Every occupied child row comes from an occupied parent row, including when
the protected set contains continuous intervals between lattice levels. -/
theorem GridRow.child_cases (hz : (P.child s ((k : ℝ) / n)).GridRow n z) :
    P.GridRow n z ∨ P.GridRow n (2 * k - z) := by
  have mirror : ((2 * k - z : ℤ) : ℝ) / n = 2 * ((k : ℝ) / n) - (z : ℝ) / n := by
    push_cast
    rw [sub_div, mul_div_assoc]
  rcases hz with hz | ⟨b, hb⟩
  · change project s ((k : ℝ) / n) ((z : ℝ) / n) ∈ P.solid at hz
    have he : project s ((k : ℝ) / n) ((z : ℝ) / n) = (z : ℝ) / n ∨
        project s ((k : ℝ) / n) ((z : ℝ) / n) = ((2 * k - z : ℤ) : ℝ) / n := by
      rw [mirror]
      unfold project
      split
      · exact min_choice _ _
      exact max_choice _ _
    rcases he with he | he
    · exact .inl (.inl (he ▸ hz))
    exact .inr (.inl (he ▸ hz))
  let xs := P.retained s ((k : ℝ) / n)
  have mem : ((z : ℝ) / n, b) ∈ xs ∨ ((z : ℝ) / n, b) ∈ reflected ((k : ℝ) / n) xs := by
    cases s <;> simpa only [xs, child, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      or_comm] using hb
  rcases mem with hx | hx
  · exact .inl (.inr ⟨b, (List.mem_filter.mp hx).1⟩)
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hx
  have eq : 2 * ((k : ℝ) / n) - x.1 = (z : ℝ) / n := congrArg Prod.fst he
  right
  right
  refine ⟨x.2, ?_⟩
  rw [mirror, ← eq, sub_sub_cancel, Prod.mk.eta]
  exact (List.mem_filter.mp (List.mem_reverse.mp hx)).1

/-- Both exterior products inherit the same bound `3 * J + 2 * w` at the next depth. -/
theorem GridRoom.child (h : P.GridRoom n M r w (d + 1)) (ht : P.GridRow n t)
    (hk : |k - t| ≤ (w : ℤ)) (s : Bool) :
    (P.child s ((k : ℝ) / n)).GridRoom n M r w d := by
  obtain ⟨J, rows, hm⟩ := h
  rw [BoxFrame.rowThreshold, max_lt_iff] at hm
  have ht' : |t| ≤ (J : ℤ) := rows ⟨t, ht⟩
  refine ⟨3 * J + 2 * w, ?_, hm.2⟩
  rintro ⟨z, hz⟩
  change |z| ≤ _
  rcases hz.child_cases with hz | hz
  · have : |z| ≤ (J : ℤ) := rows ⟨z, hz⟩
    omega
  have : |2 * k - z| ≤ (J : ℤ) := rows ⟨_, hz⟩
  rw [abs_le] at this hk ht' ⊢
  omega

/-- Each occupied row has a chart whenever a split is required. -/
theorem GridRoom.chart (h : P.GridRoom n M r w (d + 1)) (ht : P.GridRow n t)
    (hl : t - w ≤ lo) (hu : hi ≤ t + w) (hz : P.GridRow n z) :
    LatticeBand.InChart M r lo hi z := by
  obtain ⟨J, rows, hm⟩ := h
  rw [BoxFrame.rowThreshold, max_lt_iff] at hm
  have ht' : |t| ≤ (J : ℤ) := rows ⟨t, ht⟩
  have hz' : |z| ≤ (J : ℤ) := rows ⟨z, hz⟩
  rw [abs_le] at ht'
  apply LatticeBand.InChart.of_bounds (B := (J : ℤ) + w) <;> omega

/-- The same threshold supplies the center budget of the physical frame. -/
theorem GridRoom.centers {B : BoxFrame M} (h : P.GridRoom n M r w d)
    (a : B.CenterRows P n) : BoxFrame.RowRoom M r w d a.row :=
  BoxFrame.RowRoom.pull h fun i ↦
    ⟨a.row i, (a.covers.all i).imp_right fun h ↦ ⟨a.tag i, h⟩⟩

namespace LatticeBand

variable [NeZero M] {u v : Tile M} {l b : ℤ}

private theorem retained (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (hz : (z : ZMod M) = u.2 - u.1) (hc : InChart M r lo hi z) (hs : (z : ℝ) / n ∈ P.solid)
    (hv : Near 2 u v) (half : bandHalf k s (v, 0)) : if s then z < k else k < z := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hv
  rw [abs_le] at ha hb
  have hp := h.pivot
  have hg := h.solid z hs
  unfold InChart at hc
  let y := if s then z - k + b - a else k - z + a - b
  by_contra hwrong
  have hy : 0 < y ∧ 2 * y < (M : ℤ) := by
    unfold y
    split_ifs at * <;> omega
  have he : bandHeight k s (move u a b) = -(y : ZMod M) := by
    cases s <;> simp [bandHeight, y, move, hz] <;> ring
  have val : ((y : ZMod M).val : ℤ) = y := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  change 0 < (bandHeight k s (move u a b)).val ∧ 2 * (bandHeight k s (move u a b)).val < M at half
  rw [he, ZMod.neg_val, ite_eq_right (ZMod.val_pos.mp (by omega))] at half
  omega

/-- The retained witness and its reflected lift both lie in the projected child solid.
The side is tested on the actual nearby tile, including the opposite torus seam. -/
theorem protected_pair (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (hz : (z : ZMod M) = u.2 - u.1) (hc : InChart M r lo hi z) (hs : (z : ℝ) / n ∈ P.solid)
    (hv : Near 2 u v) (half : bandHalf k s (v, 0)) :
    let Q := P.child s ((k : ℝ) / n)
    (z : ℝ) / n ∈ Q.solid ∧ ((2 * k - z : ℤ) : ℝ) / n ∈ Q.solid ∧
      ((2 * k - z : ℤ) : ZMod M) = (diagCorner k u).2 - (diagCorner k u).1 := by
  intro Q
  have side := h.retained hk hz hc hs hv half
  have he : project s ((k : ℝ) / n) ((z : ℝ) / n) = (z : ℝ) / n := by
    cases s
    · have hle := div_le_div_of_nonneg_right
        (by exact_mod_cast (show k < z from side).le : (k : ℝ) ≤ z) (Nat.cast_nonneg (α := ℝ) n)
      simp [project]
      linarith
    have hle := div_le_div_of_nonneg_right
      (by exact_mod_cast (show z < k from side).le : (z : ℝ) ≤ k) (Nat.cast_nonneg (α := ℝ) n)
    simp [project]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · change project s _ _ ∈ P.solid
    rwa [he]
  · change project s _ _ ∈ P.solid
    have inv (q x : ℝ) : project s q (2 * q - x) = project s q x := by
      simp [project, min_comm, max_comm]
    push_cast
    rwa [sub_div, mul_div_assoc, inv, he]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hz, diagCorner]
  ring

/-- Both physical copies satisfy the child protection test, with the original
two-tile allowance, in any chart containing the child solid rows. -/
theorem nearProtected_pair (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (hv : NearProtected P n r lo hi v) (half : bandHalf k s (v, 0))
    (chart : ∀ z : ℤ, (z : ℝ) / n ∈ (P.child s ((k : ℝ) / n)).solid → InChart M r l b z) :
    let Q := P.child s ((k : ℝ) / n)
    NearProtected Q n r l b v ∧ NearProtected Q n r l b (diagCorner k v) := by
  obtain ⟨u, ⟨z, hz, hc, hs⟩, hn⟩ := hv
  obtain ⟨h₁, h₂, he⟩ := h.protected_pair hk hz hc hs hn half
  exact ⟨⟨u, ⟨z, hz, chart z h₁, h₁⟩, hn⟩,
    ⟨diagCorner k u, ⟨2 * k - z, he, chart _ h₂, h₂⟩, near_diagCorner k hn⟩⟩

end LatticeBand
end Inventory.Projected

namespace BoxFrame
open Classical Inventory.Projected.LatticeBand FeatureLog

/-- The wall, point and label tests for every term in one frame. -/
structure ProtectedRows (p : BoxFrame M) (P : Projected) (n r : ℕ) (lo hi : ℤ)
    (xs : List (FeatureLog M)) : Prop where
  walls : ∀ a ∈ p.terms, ∀ f, a.2.wall f → NearProtected P n r lo hi f.1
  points : ∀ a ∈ p.terms, ∀ v, a.2.Point v → NearProtected P n r lo hi v
  labels : ∀ a ∈ p.terms, a.2.Carries xs
  sites : ∀ x ∈ xs, NearProtected P n r lo hi x.site.1

namespace DiagonalModel

variable [NeZero M] {p : BoxFrame M} {xs ys : List (FeatureLog M)} {l b : ℤ}

/-- The paired protection test applies to actual walls, charged points, and transported
costs in every term of the exterior product. The child chart can be chosen afterwards. -/
theorem protected_bandSide (z : p.DiagonalModel P n r lo hi xs)
    (h : P.LatticeBand n r t lo hi) (hk : k = lo ∨ k = hi)
    (hy : ∀ x ∈ ys, x ∈ xs ∧ bandHalf k s x.site)
    (chart : ∀ i : ℤ, (i : ℝ) / n ∈ (P.child s ((k : ℝ) / n)).solid → InChart M r l b i) :
    (p.bandSide k s ys).ProtectedRows (P.child s ((k : ℝ) / n)) n r l b
      (copies (diagFlag k) ys) := by
  have href : (p.boxes.productWeight 0, p.boxes.diagram 0) ∈ p.terms :=
    p.perm.mem_iff.mpr (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  have region := (z.clear h hk s _ href).wallRegion
  have pair (v : Tile M) (hp : NearProtected P n r lo hi v) (hu : bandHalf k s (v, 0)) :=
    h.nearProtected_pair hk hp hu chart
  constructor
  · intro a ha f hf
    rw [p.bandSide_copy k s ys href ha] at hf
    simp only [retag, copyWalls] at hf
    split at hf
    · rename_i hu
      exact (pair _ (z.walls f hf) hu).1
    split at hf
    · rename_i hu
      have hh := (pair _ (z.walls (diagFlag k f) hf) hu).2
      simpa only [diagFlag, diagCorner_involutive k f.1] using hh
    contradiction
  · intro a ha v hv
    obtain ⟨x, y, rfl⟩ := (p.mem_bandSide k s ys).mp ha
    obtain ⟨_, hx⟩ := p.exterior_mem k s x
    obtain ⟨_, hy'⟩ := p.exterior_mem k s y
    have hp := z.regular _ href
    have he := z.regular _ hy'
    have hM : 4 ≤ M := by have := hp.size; have := hp.pos; omega
    have join := bandChild_join hM hp.even region hp.wall_opp
      (p.fixed_of_mem hx).1 (p.fixed_of_mem hy').1 he.source_opp he.string_opp
      (z.flux h hk s _ hx _ hy') (tags (copies (diagFlag k) ys))
    rcases (join.point_iff hM hp.even v).mp hv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (pair _ (z.protected_point hx _ hv) hu).1
    simpa only [diagCorner_involutive k v] using (pair _ (z.protected_point hy' _ hv) hu).2
  · intro a ha
    rw [p.bandSide_copy k s ys href ha]
    exact ((region.copies a.2).retag _).carries
      (fun x hx ↦ z.labels.offWall x (hy x hx).1) (fun x hx ↦ (hy x hx).2) (retag_twice _ _)
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (pair _ (z.sites x (hy x hx).1) (hy x hx).2).1
  obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hx
  exact (pair _ (z.sites y (hy y hy').1) (hy y hy').2).2

/-- With two splits left, the common period budget gives the chart at every next
pivot in either actual product. The costs follow the same split as in `placedBand`. -/
theorem next_protected {m : ℤ} (z : p.DiagonalModel P n r (t - m) (t + m) xs)
    (h : P.LatticeBand n r t (t - m) (t + m))
    (room : P.GridRoom n M r m.natAbs (d + 2)) (ht : P.GridRow n t) (s : Bool) :
    let k := if s then t - m else t + m
    let Q := P.child s ((k : ℝ) / n)
    let ys := if s then lowerTags (t - m) xs else upperTags (t - m) xs
    Q.GridRoom n M r m.natAbs (d + 1) ∧ ∀ t' : ℤ, Q.GridRow n t' →
      (p.bandSide k s ys).ProtectedRows Q n r (t' - m) (t' + m) (copies (diagFlag k) ys) := by
  intro k Q ys
  have hk : k = t - m ∨ k = t + m := by unfold k; split <;> simp
  have child := room.child ht (k := k) (by rw [abs_le]; omega) s
  refine ⟨child, fun t' ht' ↦ z.protected_bandSide h hk ?_ ?_⟩
  · intro x hx
    cases s
    · obtain ⟨hx, hu⟩ := List.mem_filter.mp hx
      have hu' : ¬bandHalf ((t - m : ℤ) : ZMod M) true x.site := by simpa using hu
      have gap := h.near_gap (f := x.site) (z.sites x hx)
      exact ⟨hx, (gap.resolve_left fun hl ↦ hu' hl.1.mem_half).1.mem_half⟩
    obtain ⟨hx, hu⟩ := List.mem_filter.mp hx
    exact ⟨hx, of_decide_eq_true hu⟩
  exact fun i hi ↦ child.chart ht' (by omega) (by omega) (.inl hi)

end DiagonalModel
end BoxFrame
end StatMech.Tiles.Diagram
