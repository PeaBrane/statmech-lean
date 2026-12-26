module

public import StatMech.FK.Tiles.SlitEndpoints

/-!
# Whole slit copies at an axis cut

A clear cut selects a slit by the tile at its origin. Both banks and either choice of
gap tag give the same answer. In each norm square, even a mixed term has precisely
the retained intervals and their reflections as its walls.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram.WallInterval

variable {M r : ℕ} {D E : Diagram M} {S : Finset (WallInterval M)} {s : WallInterval M}
  {a : Bool} {k : ZMod M}

/-- Select the half of the torus containing the origin, with `true` denoting `Half`. -/
def keep (a : Bool) (k : ZMod M) (side : Bool) (s : WallInterval M) : Bool :=
  if side then decide (Half a k s.origin.1) else !decide (Half a k s.origin.1)

/-- The slits selected for one of the two norm squares. -/
def retained (S : Finset (WallInterval M)) (a : Bool) (k : ZMod M) (side : Bool) :=
  S.filter fun s ↦ keep a k side s

private theorem wall_banks (R : Finset (WallInterval M)) (f : Flag M) :
    wall R f ↔ ∃ s ∈ R, ∃ b x, 0 ≤ x ∧ x ≤ (s.span : ℤ) ∧ f = s.edge b x :=
  wall_iff (D := ⟨wall R, 0, fun _ ↦ false, 0, fun _ ↦ none⟩) rfl

section Sides

variable (hs : Separated r S) (hw : D.wall = wall S) (hc : D.Clear r a k)

include hs hw hc

private theorem bank_half (hi : s ∈ S) (b : Bool) {x : ℤ} (hx : -1 ≤ x)
    (hx' : x ≤ (s.span : ℤ) + 1) : Half a k (s.edge b x).1 ↔ Half a k (s.tip b).1 := by
  have h := (hs.tipRun hw hi b).half hc (x - s.span) (by omega) (by omega)
  rwa [along_edge, add_sub_cancel] at h

theorem tip_half (hi : s ∈ S) (b : Bool) : Half a k (s.tip b).1 ↔ Half a k s.origin.1 := by
  cases b
  · simpa [edge, along_zero] using (bank_half hs hw hc hi false (x := 0) (by omega)
      (by omega)).symm
  have ho : D.wall s.origin := by
    apply (wall_iff hw).mpr
    exact ⟨s, hi, false, 0, le_rfl, by omega, by simp [edge, along_zero]⟩
  have h : ¬OnCut a k s.origin := fun hcut ↦ by
    have hz : |(0 : ℤ)| ≤ ((4 * r + 1 : ℕ) : ℤ) := by rw [abs_zero]; omega
    have e := (hc.flag s.origin _ hcut ⟨0, 0, hz, hz, by simp [move]⟩).1
    rw [ho] at e
    contradiction
  simpa [tip, edge, along_zero] using (not_not.mp h).symm

/-- Both banks, including the first free edge at each end, stay on the side of the origin. -/
theorem edge_half (hi : s ∈ S) (b : Bool) {x : ℤ} (hx : -1 ≤ x) (hx' : x ≤ (s.span : ℤ) + 1) :
    Half a k (s.edge b x).1 ↔ Half a k s.origin.1 :=
  (bank_half hs hw hc hi b hx hx').trans (tip_half hs hw hc hi b)

theorem gapSite_half (hi : s ∈ S) (c : SlitCopy M) (b : Bool) :
    Half a k (c.gapSite (s.tip b)).1 ↔ Half a k s.origin.1 := by
  unfold SlitCopy.gapSite tip
  rw [along_edge, opp_edge]
  split <;> exact edge_half hs hw hc hi _ (by omega) (by omega)

/-- Filtering either tip by the site of its tag keeps exactly the selected intervals. -/
theorem keep_tipCopy (hi : s ∈ S) (c : SlitCopy M) (T : Flag M → ℝ) (b side : Bool) :
    let x := (c.tipCopy s T b).tag
    (if side then decide (Half a k x.site.1) else !decide (Half a k x.site.1)) =
      keep a k side s := by
  simp only [SlitCopy.tipCopy, keep, gapSite_half hs hw hc hi]

/-- The fragment follows the same filter regardless of its designated bank or parity. -/
theorem keep_fragmentCopy (hi : s ∈ S) (c : SlitCopy M) (F : Flag M → ℝ) (side : Bool) :
    let x := (c.fragmentCopy s F).tag
    (if side then decide (Half a k x.site.1) else !decide (Half a k x.site.1)) =
      keep a k side s := by
  simp only [SlitCopy.fragmentCopy, keep, gapSite_half hs hw hc hi]

/-- Filtering intervals draws the exact restriction of the parent wall to that half. -/
theorem wall_retained (side : Bool) (f : Flag M) :
    wall (retained S a k side) f ↔ D.wall f ∧
      (if side then decide (Half a k f.1) else !decide (Half a k f.1)) = true := by
  rw [wall_banks, wall_iff hw]
  constructor
  · rintro ⟨s, h, b, x, hx, hx', rfl⟩
    obtain ⟨hi, he⟩ := mem_filter.mp h
    refine ⟨⟨s, hi, b, x, hx, hx', rfl⟩, ?_⟩
    rw [edge_half hs hw hc hi b (by omega) (by omega)]
    exact he
  rintro ⟨⟨s, hi, b, x, hx, hx', rfl⟩, he⟩
  rw [edge_half hs hw hc hi b (by omega) (by omega)] at he
  exact ⟨s, mem_filter.mpr ⟨hi, he⟩, b, x, hx, hx', rfl⟩

end Sides

/-- Axis reflection with the orientation restored is an involution on intervals. -/
theorem axis_involutive (a : Bool) (k : ZMod M) :
    Function.Involutive (fun s : WallInterval M ↦ s.reflected (mirror a k)) := by
  intro s
  simp [reflected, mirror_opp, mirror_mirror, opp_opp]

theorem axis_injective (a : Bool) (k : ZMod M) :
    Function.Injective (fun s : WallInterval M ↦ s.reflected (mirror a k)) :=
  (axis_involutive a k).injective

private theorem axis_edge (s : WallInterval M) (a : Bool) (k : ZMod M) (b : Bool) (x : ℤ) :
    (s.reflected (mirror a k)).edge b x = mirror a k (s.edge (!b) (s.span - x)) := by
  rw [← opp_edge, mirror_opp]
  cases b <;> simp [reflected, edge, (BankReflection.axis a k).along_opp,
    mirror_opp, opp_opp]

private theorem axis_wall_image (R : Finset (WallInterval M)) (a : Bool) (k : ZMod M)
    (f : Flag M) :
    wall (R.image fun s ↦ s.reflected (mirror a k)) f ↔ wall R (mirror a k f) := by
  rw [wall_banks, wall_banks]
  constructor
  · rintro ⟨t, ht, b, x, hx, hx', rfl⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    change x ≤ (s.span : ℤ) at hx'
    exact ⟨s, hs, !b, s.span - x, by omega, by omega, by rw [axis_edge, mirror_mirror]⟩
  rintro ⟨s, hs, b, x, hx, hx', he⟩
  refine ⟨_, mem_image_of_mem (fun t ↦ t.reflected (mirror a k)) hs, !b, s.span - x,
    by omega, show _ ≤ (s.span : ℤ) by omega, ?_⟩
  rw [axis_edge, Bool.not_not, sub_sub_cancel, ← he, mirror_mirror]

private theorem wall_union (R U : Finset (WallInterval M)) (f : Flag M) :
    wall (R ∪ U) f ↔ wall R f ∨ wall U f := by
  simp only [wall, decide_eq_true_eq, mem_union, or_and_right, exists_or]

variable [NeZero M] (hs : Separated r S) (hw : D.wall = wall S) (hc : D.Clear r a k)
  (he : Even M)

include hs hw hc he

theorem keep_reflected (hi : s ∈ S) (side : Bool) :
    keep a k side (s.reflected (mirror a k)) = !(keep a k side s) := by
  have h : Half a k (opp s.origin).1 ↔ Half a k s.origin.1 := by
    simpa [tip, edge, along_zero] using tip_half hs hw hc hi true
  have e : Half a k (s.reflected (mirror a k)).origin.1 ↔ ¬Half a k s.origin.1 := by
    change Half a k (opp (mirror a k s.origin)).1 ↔ _
    rw [← mirror_opp, mirror_eq, half_mirrorTile he, h]
  cases side <;> simp [keep, e]

/-- No retained interval coincides with any reflected retained interval. -/
theorem axis_disjoint (side : Bool) :
    Disjoint (retained S a k side)
      ((retained S a k side).image fun s ↦ s.reflected (mirror a k)) := by
  refine disjoint_left.mpr ?_
  intro t ht ht'
  obtain ⟨s, hi, rfl⟩ := mem_image.mp ht'
  obtain ⟨hs', h⟩ := mem_filter.mp hi
  have h' := (mem_filter.mp ht).2
  simp only [keep_reflected hs hw hc he hs', h, Bool.not_true, Bool.false_eq_true] at h'

/-- The axis child has exactly twice as many interval indices as its retained half. -/
theorem axis_card (side : Bool) :
    let R := retained S a k side
    (R ∪ R.image (fun s ↦ s.reflected (mirror a k))).card = 2 * R.card := by
  intro R
  rw [card_union_of_disjoint (axis_disjoint hs hw hc he side),
    card_image_of_injective _ (axis_injective a k), two_mul]

/-- The two interval families also have disjoint supports as sets of flags. -/
theorem axis_wall_disjoint (side : Bool) (f : Flag M) :
    let R := retained S a k side
    wall R f → ¬wall (R.image fun s ↦ s.reflected (mirror a k)) f := by
  dsimp only
  rw [axis_wall_image, wall_retained hs hw hc, wall_retained hs hw hc]
  have e : Half a k (mirror a k f).1 ↔ ¬Half a k f.1 := by
    rw [mirror_eq, half_mirrorTile he]
  cases side <;> by_cases h : Half a k f.1 <;> simp [e, h]

/-- The wall of either axis child, allowing mixed terms with the same parent wall,
is exactly the union of all retained slits and their reflected copies. -/
theorem axis_child_wall (hE : D.wall = E.wall) (side : Bool) :
    let R := retained S a k side
    (if side then join a k D (E.reflect a k) else join a k (E.reflect a k) D).wall =
      wall (R ∪ R.image fun s ↦ s.reflected (mirror a k)) := by
  intro R
  funext f
  apply Bool.eq_iff_iff.mpr
  rw [wall_union, axis_wall_image, wall_retained hs hw hc, wall_retained hs hw hc]
  have e : Half a k (mirror a k f).1 ↔ ¬Half a k f.1 := by
    rw [mirror_eq, half_mirrorTile he]
  cases side <;> by_cases h : Half a k f.1 <;> simp [join, reflect, e, h, hE]

end StatMech.Tiles.Diagram.WallInterval
