module

public import StatMech.FK.Tiles.AngularFamily
public import StatMech.FK.Tiles.DiagonalModel

/-!
# Exact lattice medians throughout an extraction

Changing the band width preserves the two ordered label lists at every step of a safe
history. Choose the width in whole rows once per mesh. Every median of a reachable
inventory then has integral cuts, with no loss of spacing at later nodes. The signed
intercepts use the time coordinate `y - x`. In a common chart the actual box products
have these projected inventories, with one index per selected copy.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles
open Diagram Diagram.Inventory Diagram.Inventory.Projected

namespace AngularFamily

variable {ν : Type*} {F : AngularFamily ν} {p : ν} {n r d : ℕ} {U V : Projected}
  {xs ys : List (ℝ × Bool)} {x : ℝ × Bool} {c : Bool}

/-- Change just the half-width, keeping all nodes, seeds and choices of children. -/
def changeWidth (F : AngularFamily ν) (w : ℝ) (hw : 0 < w) (hs : w ≤ F.gap / 4) :
    AngularFamily ν :=
  { F with width := w, pos := hw, small := hs }

private theorem match_split (labels : V.copies.map Prod.snd = U.copies.map Prod.snd)
    (he : U.copies = xs ++ x :: ys) (hm : xs.length = U.copies.length / 2) :
    ∃ us y vs, V.copies = us ++ y :: vs ∧ us.length = V.copies.length / 2 ∧
      us.map Prod.snd = xs.map Prod.snd ∧ y.2 = x.2 ∧ vs.map Prod.snd = ys.map Prod.snd := by
  have len : V.copies.length = U.copies.length := by simpa using congrArg List.length labels
  rw [he, List.map_append, List.map_cons] at labels
  obtain ⟨us, zs, hv, hu, hz⟩ := List.map_eq_append_iff.mp labels
  obtain ⟨y, vs, rfl, hy, hs⟩ := List.map_eq_cons_iff.mp hz
  refine ⟨us, y, vs, hv, ?_, hu, hy, hs⟩
  rw [len, ← hm]
  simpa using congrArg List.length hu

/-- The same branch at any admissible width has the same list of insertion types.
The induction includes terminal nodes, even if the median has exhausted the list. -/
theorem Live.changeWidth (h : F.Live p d U) (safe : U.Safe F.gap)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ F.gap / 4) :
    ∃ V, (F.changeWidth w hw hs).Live p d V ∧ V.Safe F.gap ∧
      V.copies.map Prod.snd = U.copies.map Prod.snd := by
  induction h with
  | start reach seed => exact ⟨_, .start reach seed, safe, rfl⟩
  | @step p d U x h hu mid lo ih =>
    obtain ⟨V, hv, sv, eq⟩ := ih hu
    obtain ⟨xs, ys, he, hm⟩ := mid
    obtain ⟨us, y, vs, he', hm', hl, _, hr⟩ := match_split eq he hm
    have step := Live.step hv sv ⟨us, vs, he', hm'⟩ lo
    obtain ⟨_, _, el, er⟩ := hu.children he F.pos F.small
    obtain ⟨sl, sr, el', er'⟩ := sv.children he' hw hs
    refine ⟨_, step, ?_⟩
    cases lo
    · exact ⟨sr, er'.trans (by rw [hr]; exact er.symm)⟩
    · exact ⟨sl, el'.trans (by rw [hl]; exact el.symm)⟩

theorem Active.changeWidth (h : F.Active p c) (w : ℝ) (hw : 0 < w) (hs : w ≤ F.gap / 4) :
    (F.changeWidth w hw hs).Active p c := by
  obtain ⟨d, U, x, hu, su, ⟨xs, ys, he, hm⟩, rfl⟩ := h
  obtain ⟨V, hv, sv, eq⟩ := hu.changeWidth su w hw hs
  obtain ⟨us, y, vs, he', hm', _, hy, _⟩ := match_split eq he hm
  exact ⟨d, V, y, hv, sv, ⟨us, vs, he', hm'⟩, hy.symm⟩

/-- Both directions matter if the graph identifies two different histories. -/
theorem active_changeWidth (w : ℝ) (hw : 0 < w) (hs : w ≤ F.gap / 4) :
    (F.changeWidth w hw hs).Active p c ↔ F.Active p c :=
  ⟨fun h ↦ h.changeWidth F.width F.pos F.small, fun h ↦ h.changeWidth w hw hs⟩

/-- Only seeds reachable through axis cuts need lattice coordinates. -/
def GridSeeds (F : AngularFamily ν) (n : ℕ) : Prop :=
  ∀ ⦃p d U⦄, F.AxisReach p → F.seed p = some (d, U) → U.OnGrid n

/-- Every selected center stays on the same lattice throughout the recursion. -/
theorem Live.onGrid (h : F.Live p d U) (seed : F.GridSeeds n)
    (width : F.width = bandWidth n F.gap) : U.OnGrid n := by
  induction h with
  | start reach eq => exact seed reach eq
  | @step p d U x h hu mid lo ih =>
    obtain ⟨xs, ys, eq, _⟩ := mid
    obtain ⟨t, ht⟩ := ih x (by simp [eq])
    cases lo
    · apply ih.child false (t := t + bandRows n F.gap)
      simp [ht, width, bandWidth, add_div]
    · apply ih.child true (t := t - bandRows n F.gap)
      simp [ht, width, bandWidth, sub_div]

/-- Both children of the actual integer cuts, with the signs and list order used by
the upper median recurrence. The gap does not depend on the remaining depth. -/
structure MedianBand (F : AngularFamily ν) (n r : ℕ) (p : ν) (d : ℕ) (U : Projected)
    (t lo hi : ℤ) (c : Bool) : Prop where
  pivot : Median U ((t : ℝ) / n, c)
  band : U.LatticeBand n r t lo hi
  lower : F.Live (F.child p true) d (U.child true ((lo : ℝ) / n))
  upper : F.Live (F.child p false) d (U.child false ((hi : ℝ) / n))
  lowerSafe : (U.child true ((lo : ℝ) / n)).Safe F.gap
  upperSafe : (U.child false ((hi : ℝ) / n)).Safe F.gap
  lowerGrid : (U.child true ((lo : ℝ) / n)).OnGrid n
  upperGrid : (U.child false ((hi : ℝ) / n)).OnGrid n
  labels : ∃ a b, U.copies.map Prod.snd = a ++ c :: b ∧ a.length = U.copies.length / 2 ∧
    (U.child true ((lo : ℝ) / n)).copies.map Prod.snd = a ++ a.reverse ∧
    (U.child false ((hi : ℝ) / n)).copies.map Prod.snd = b.reverse ++ b

/-- At every live split the two signed intercepts agree exactly with the centers
used by the rule. The same integer half-width works at every pivot. -/
theorem Live.medianBand (h : F.Live p (d + 1) U) (safe : U.Safe F.gap) (mid : Median U x)
    (seed : F.GridSeeds n) (width : F.width = bandWidth n F.gap)
    (hn : 0 < n) (fine : 8 * (8 * (r : ℝ) + 16) ≤ n * F.gap) :
    ∃ t : ℤ, x.1 = (t : ℝ) / n ∧
      F.MedianBand n r p d U t (t - bandRows n F.gap) (t + bandRows n F.gap) x.2 := by
  obtain ⟨xs, ys, he, hm⟩ := mid
  obtain ⟨t, ht, hl, hr, band, sl, sr, gl, gr⟩ :=
    safe.lattice_children (h.onGrid seed width) he hn fine
  have left := h.step safe ⟨xs, ys, he, hm⟩ true
  have right := h.step safe ⟨xs, ys, he, hm⟩ false
  obtain ⟨_, _, el, er⟩ := safe.children he F.pos F.small
  rw [width, hl] at el
  rw [width, hr] at er
  simp only [ite_true, width, hl] at left
  simp only [Bool.false_eq_true, ite_false, width, hr] at right
  rw [hl] at sl gl
  rw [hr] at sr gr
  refine ⟨t, ht, ?_, band, left, right, sl, sr, gl, gr, xs.map Prod.snd, ys.map Prod.snd,
    by simp [he], by simpa using hm, el, er⟩
  rw [← ht, Prod.mk.eta]
  exact ⟨xs, ys, he, hm⟩

/-- Choose a new width at each mesh, without changing the set of active labels.
The threshold precedes the choice of family, seeds, horizon and volume. -/
theorem eventually_medianBand {α g : ℝ} (ha : 0 < α) (hg : 64 * α < g) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ ⌊n * α⌋₊ ∧ g / 16 ≤ bandWidth n g ∧ bandWidth n g ≤ g / 8 ∧
      ∀ (F : AngularFamily ν), F.gap = g → F.GridSeeds n →
        ∃ (hw : 0 < bandWidth n g) (hs : bandWidth n g ≤ F.gap / 4),
          let G := F.changeWidth (bandWidth n g) hw hs
          ∀ p c, (G.Active p c ↔ F.Active p c) ∧
            (F.Active p c → ∃ d U t, G.Live p (d + 1) U ∧ U.Safe g ∧
              G.MedianBand n ⌊n * α⌋₊ p d U t (t - bandRows n g) (t + bandRows n g) c) := by
  filter_upwards [eventually_fine ha hg] with n h
  obtain ⟨hn, hr, hf, hw, hl, hs⟩ := h
  have hu := (bandWidth_bounds (g := g) hn (by
    linarith [Nat.cast_nonneg (α := ℝ) ⌊n * α⌋₊])).2
  refine ⟨hr, hl, hu, ?_⟩
  intro F eq seed
  subst g
  refine ⟨hw, hs, ?_⟩
  intro G p c
  have he : G.Active p c ↔ F.Active p c := active_changeWidth _ hw hs
  refine ⟨he, fun h ↦ ?_⟩
  obtain ⟨d, U, x, live, safe, mid, rfl⟩ := he.mpr h
  obtain ⟨t, _, band⟩ := live.medianBand safe mid seed rfl hn hf
  exact ⟨d, U, t, live, safe, band⟩

end AngularFamily

namespace Diagram.Inventory.Projected

variable {ι : Type} {U : Projected} {a : ι → ℝ × Bool} {s : Bool} {q : ℝ}

/-- Every physical box projects either to a protected level or to a listed copy.
Each listed copy has exactly one physical index, even when labels repeat. -/
structure Covers (U : Projected) (a : ι → ℝ × Bool) : Prop where
  all : ∀ i, (a i).1 ∈ U.solid ∨ a i ∈ U.copies
  unique : ∀ x ∈ U.copies, ∃! i, a i = x

private def flipAt (q : ℝ) (x : ℝ × Bool) : ℝ × Bool := (2 * q - x.1, x.2)

private theorem mem_side (x : ℝ × Bool) :
    x ∈ (U.child s q).copies ↔
      x ∈ U.retained s q ∨ ∃ y ∈ U.retained s q, flipAt q y = x := by
  cases s <;> simp [child, reflected, flipAt, or_comm]

/-- Doubling the indices on the retained side gives a unique physical index for
each copy of the projected child, including the reflected half. -/
theorem Covers.double (h : U.Covers a) {I : ι → Prop}
    (keep : ∀ i, I i ↔ if s then (a i).1 < q else q < (a i).1) :
    (U.child s q).Covers (Sum.elim (fun i : Subtype I ↦ a i.val)
      (fun i : Subtype I ↦ (2 * q - (a i.val).1, (a i.val).2))) := by
  have side (i : Subtype I) := (keep i.val).mp i.property
  have select (i : Subtype I) (hi : a i.val ∈ U.copies) : a i.val ∈ U.retained s q :=
    List.mem_filter.mpr ⟨hi, decide_eq_true (side i)⟩
  have disjoint (i j : Subtype I) : a i.val ≠ flipAt q (a j.val) := by
    intro eq
    have he : (a i.val).1 = 2 * q - (a j.val).1 := congrArg Prod.fst eq
    have hi := side i
    have hj := side j
    cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hi hj <;> linarith
  have one (x) (hx : x ∈ U.retained s q) : ∃! i : Subtype I, a i.val = x := by
    obtain ⟨hx, ht⟩ := List.mem_filter.mp hx
    obtain ⟨i, rfl, hi⟩ := h.unique _ hx
    refine ⟨⟨i, (keep i).mpr (of_decide_eq_true ht)⟩, rfl, ?_⟩
    exact fun j hj ↦ Subtype.ext (hi _ hj)
  constructor
  · rintro (i | i)
    · rcases h.all i.val with hi | hi
      · left
        change project s q (a i.val).1 ∈ U.solid
        have he : project s q (a i.val).1 = (a i.val).1 := by
          have hq := side i
          cases s <;> simp [project] at hq ⊢ <;> linarith
        rwa [he]
      exact .inr ((mem_side _).mpr (.inl (select i hi)))
    rcases h.all i.val with hi | hi
    · left
      change project s q (2 * q - (a i.val).1) ∈ U.solid
      have he : project s q (2 * q - (a i.val).1) = (a i.val).1 := by
        have hq := side i
        cases s <;> simp [project] at hq ⊢ <;> linarith
      rwa [he]
    exact .inr ((mem_side _).mpr (.inr ⟨_, select i hi, rfl⟩))
  intro x hx
  rcases (mem_side _).mp hx with hx | ⟨y, hy, rfl⟩
  · obtain ⟨i, rfl, hi⟩ := one _ hx
    refine ⟨.inl i, rfl, ?_⟩
    rintro (j | j) hj
    · exact congrArg Sum.inl (hi j hj)
    exact (disjoint i j hj.symm).elim
  obtain ⟨i, rfl, hi⟩ := one _ hy
  have inv : Function.Involutive (flipAt q) := by
    rintro ⟨u, b⟩
    simp [flipAt]
  refine ⟨.inr i, rfl, ?_⟩
  rintro (j | j) hj
  · exact (disjoint j i hj).elim
  exact congrArg Sum.inr (hi j (inv.injective hj))

end Diagram.Inventory.Projected

namespace Diagram.BoxFrame

variable {M n r : ℕ} {B : BoxFrame M} {U : Projected} {k t lo hi : ℤ}

/-- A signed row and insertion type for each actual box in the product. -/
structure CenterRows (B : BoxFrame M) (U : Projected) (n : ℕ) where
  row : B.ι → ℤ
  tag : B.ι → Bool
  lift : ∀ i, (row i : ZMod M) = (B.boxes.center i).2 - (B.boxes.center i).1
  covers : U.Covers fun i ↦ ((row i : ℝ) / n, tag i)

namespace CenterRows

theorem onGrid (z : B.CenterRows U n) : U.OnGrid n := by
  intro x hx
  obtain ⟨i, rfl, _⟩ := z.covers.unique x hx
  exact ⟨z.row i, rfl⟩

/-- The same signed chart also supplies the center hypotheses of the diagonal model. -/
theorem centerLift (z : B.CenterRows U n)
    (chart : ∀ i, LatticeBand.InChart M r lo hi (z.row i)) (i : B.ι) :
    LatticeBand.CenterLift U n r lo hi (B.boxes.center i) :=
  ⟨z.row i, z.lift i, chart i, (z.covers.all i).imp_right fun hi ↦ ⟨z.tag i, hi⟩⟩

variable [NeZero M]

/-- A signed lift within the half period tests the same side as the torus center. -/
theorem half_iff (z : B.CenterRows U n) (hn : 0 < n) (s : Bool) (i : B.ι)
    (room : 2 * |k - z.row i| < (M : ℤ)) :
    bandHalf k s (B.boxes.center i, 0) ↔
      if s then (z.row i : ℝ) / n < (k : ℝ) / n else (k : ℝ) / n < (z.row i : ℝ) / n := by
  let d := if s then k - z.row i else z.row i - k
  have eq : bandHeight k s (B.boxes.center i) = (d : ZMod M) := by
    cases s <;> simp [bandHeight, d, z.lift]
  have hroom : 2 * |d| < (M : ℤ) := by
    unfold d
    split
    · exact room
    rwa [abs_sub_comm]
  have side : (if s then (z.row i : ℝ) / n < (k : ℝ) / n
      else (k : ℝ) / n < (z.row i : ℝ) / n) ↔ 0 < d := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    cases s <;> simp [d, div_lt_div_iff_of_pos_right hn']
  rw [side, bandHalf, eq]
  rw [abs_eq_max_neg] at hroom
  by_cases hd : 0 ≤ d
  · have hv : ((d : ZMod M).val : ℤ) = d := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hd (by omega)]
    omega
  have hv : (((-d : ℤ) : ZMod M).val : ℤ) = -d := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  have nz : ((-d : ℤ) : ZMod M) ≠ 0 := ZMod.val_pos.mp (by omega)
  rw [show (d : ZMod M) = -((-d : ℤ) : ZMod M) by simp, ZMod.neg_val, ite_eq_right nz]
  omega

/-- The actual retained and mirrored factors cover the projected child exactly.
The reflected row is `2 * k - z` and both indices inherit the insertion type. -/
def bandSide (z : B.CenterRows U n) (hn : 0 < n) (s : Bool) (tags : List (FeatureLog M))
    (room : ∀ i, 2 * |k - z.row i| < (M : ℤ)) :
    (B.bandSide k s tags).CenterRows (U.child s ((k : ℝ) / n)) n := by
  let I := fun i ↦ bandHalf k s (B.boxes.center i, 0)
  let f : Subtype I → ℤ := fun i ↦ z.row i.val
  let b : Subtype I → Bool := fun i ↦ z.tag i.val
  refine ⟨Sum.elim f (fun i ↦ 2 * k - f i), Sum.elim b b, ?_, ?_⟩
  · rintro (i | i)
    · exact z.lift i.val
    change ((2 * k - z.row i.val : ℤ) : ZMod M) =
      (diagCorner k (B.boxes.center i.val)).2 - (diagCorner k (B.boxes.center i.val)).1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, z.lift, diagCorner]
    ring
  have h := z.covers.double (I := I) (s := s) (q := (k : ℝ) / n)
    (fun i ↦ z.half_iff hn s i (room i))
  change (U.child s ((k : ℝ) / n)).Covers (fun i : Subtype I ⊕ Subtype I ↦
    ((Sum.elim f (fun j ↦ 2 * k - f j) i : ℤ) / (n : ℝ), Sum.elim b b i))
  convert h using 1
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change (((2 * k - f i : ℤ) : ℝ) / n, b i) = (2 * ((k : ℝ) / n) - (f i : ℝ) / n, b i)
    push_cast
    rw [sub_div, mul_div_assoc]

end CenterRows
end Diagram.BoxFrame

namespace AngularFamily.MedianBand
open Diagram.BoxFrame.DiagonalModel

/-- Join the center inventories to the placed exterior products. These are the two
projected children of `MedianBand.lower` and `MedianBand.upper`. Only the parent needs a
diagonal model. Its signed chart must contain the chosen lifts of the box centers. -/
def products {ν : Type*} {F : AngularFamily ν} {p : ν} {d n r M : ℕ} [NeZero M]
    {U : Projected} {c : Bool} {t lo hi : ℤ} {B : BoxFrame M} {tags : List (FeatureLog M)}
    (h : F.MedianBand n r p d U t lo hi c) (hn : 0 < n) (z : B.CenterRows U n)
    (chart : ∀ i, LatticeBand.InChart M r lo hi (z.row i))
    (model : B.DiagonalModel U n r lo hi tags) :
    let L := B.bandSide lo true (lowerTags lo tags)
    let R := B.bandSide hi false (upperTags lo tags)
    L.CenterRows (U.child true ((lo : ℝ) / n)) n ×
      R.CenterRows (U.child false ((hi : ℝ) / n)) n × PlacedBand r B.terms L.terms R.terms := by
  have room (k : ℤ) (hk : k = lo ∨ k = hi) (i : B.ι) : 2 * |k - z.row i| < (M : ℤ) := by
    have hp := h.band.pivot
    have hc := chart i
    unfold LatticeBand.InChart at hc
    rw [abs_eq_max_neg]
    omega
  exact ⟨z.bandSide hn true _ (room lo (.inl rfl)), z.bandSide hn false _ (room hi (.inr rfl)),
    model.placedBand h.band⟩

end AngularFamily.MedianBand
end StatMech.Tiles
