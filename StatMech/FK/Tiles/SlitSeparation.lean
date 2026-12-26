module

public import StatMech.FK.Tiles.SlitEndpoints
public import StatMech.FK.Tiles.BandRegular

/-!
# Separation of reflected wall intervals

The retained slits and their images stay separated at the original scale. Each flag of a
reflected slit is the image of a flag of the other bank. A collar around the retained flags
therefore excludes every reflected flag, including near the opposite seam of the torus.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram.WallInterval

variable {M r : ℕ} {S T : Finset (WallInterval M)} {m : Flag M → Flag M}

/-- The edge of the parent drawn at coordinate `x` on bank `b` of the reflected slit. -/
theorem reflected_edge (hm : BankReflection m) (s : WallInterval M) (b : Bool) (x : ℤ) :
    (s.reflected m).edge b x = m (s.edge (!b) (s.span - x)) := by
  rw [← opp_edge, hm.swap]
  cases b <;> simp [edge, reflected, hm.along_opp, hm.swap, opp_opp]

theorem reflected_involutive (hm : BankReflection m) (hi : Function.Involutive m) :
    Function.Involutive (fun s : WallInterval M ↦ s.reflected m) := by
  intro s
  simp only [reflected, hm.swap, hi _, opp_opp]

theorem Separated.subset (hs : Separated r S) (h : T ⊆ S) : Separated r T where
  pos := hs.pos
  long s h' := hs.long s (h h')
  short s h' := hs.short s (h h')
  apart s h' t h'' := hs.apart s (h h') t (h h'')

/-- Doubling a retained family keeps the slit geometry and loses no occurrences. -/
structure DoubleSeparated (r : ℕ) (S : Finset (WallInterval M)) (m : Flag M → Flag M) :
    Prop where
  injective : Function.Injective (fun s : WallInterval M ↦ s.reflected m)
  disjoint : Disjoint S (S.image (·.reflected m))
  separated : Separated r (S ∪ S.image (·.reflected m))

theorem DoubleSeparated.card (h : DoubleSeparated r S m) :
    (S ∪ S.image (·.reflected m)).card = 2 * S.card := by
  rw [card_union_of_disjoint h.disjoint, card_image_of_injective _ h.injective, two_mul]

private theorem wall_edge {s : WallInterval M} (hs : s ∈ S) (b : Bool) {x : ℤ}
    (hx : 0 ≤ x) (hx' : x ≤ s.span) : wall S (s.edge b x) := by
  rw [wall, decide_eq_true_eq]
  exact ⟨s, hs, b, ⟨x.toNat, by omega⟩, by simp [Int.toNat_of_nonneg hx]⟩

private theorem center (f : Flag M) : Near (4 * r) f.1 f.1 :=
  ⟨0, 0, by simp, by simp, by simp [move]⟩

/-- Double a separated family using an involutive reflection preserving nearness. The
retained side excludes its image and contains the radius-`4 * r` collar of each wall flag. -/
theorem Separated.double (hs : Separated r S) (hm : BankReflection m)
    (hi : Function.Involutive m)
    (hn : ∀ f g : Flag M, Near (4 * r) f.1 g.1 → Near (4 * r) (m f).1 (m g).1)
    (p : Flag M → Prop) (ha : ∀ f, p f → ¬p (m f))
    (hc : ∀ f, wall S f → ∀ g : Flag M, Near (4 * r) f.1 g.1 → p g) :
    DoubleSeparated r S m := by
  have cross {s t : WallInterval M} (hs' : s ∈ S) (ht : t ∈ S) (b c : Bool)
      (x y : ℤ) (hx : 0 ≤ x) (hx' : x ≤ s.span) (hy : 0 ≤ y) (hy' : y ≤ t.span) :
      ¬Near (4 * r) (s.edge b x).1 ((t.reflected m).edge c y).1 := by
    rw [reflected_edge hm]
    intro h
    exact ha _ (hc _ (wall_edge ht (!c) (x := t.span - y) (by omega) (by omega)) _ (center _))
      (hc _ (wall_edge hs' b hx hx') _ h)
  refine ⟨(reflected_involutive hm hi).injective, ?_, hs.pos, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun s hs' h ↦ ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact cross hs' ht false false 0 0 le_rfl (by simp) le_rfl (by simp) (center _)
  · intro s h
    rcases mem_union.mp h with h | h
    · exact hs.long _ h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact hs.long t ht
  · intro s h
    rcases mem_union.mp h with h | h
    · exact hs.short _ h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact hs.short t ht
  intro s h t h' b c x y hx hx' hy hy' hxy
  rcases mem_union.mp h with h | h <;> rcases mem_union.mp h' with h' | h'
  · exact hs.apart s h t h' b c x y hx hx' hy hy' hxy
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
    exact (cross h hu b c x y hx hx' hy hy' hxy).elim
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact (cross h' hu c b y x hy hy' hx hx' (near_symm hxy)).elim
  obtain ⟨u, hu, rfl⟩ := mem_image.mp h
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h'
  change x ≤ (u.span : ℤ) at hx'
  change y ≤ (v.span : ℤ) at hy'
  rw [reflected_edge hm, reflected_edge hm] at hxy
  have e := hn _ _ hxy
  simp only [hi _] at e
  have eq := hs.apart u hu v hv (!b) (!c) (u.span - x) (v.span - y)
    (by omega) (by omega) (by omega) (by omega) e
  exact congrArg (·.reflected m) eq

variable [NeZero M] {D : Diagram M} {k : ZMod M}

omit [NeZero M] in
private theorem parent_wall (hw : D.wall = wall S) (h : T ⊆ S) {f : Flag M}
    (hf : wall T f) : D.wall f := by
  rw [wall, decide_eq_true_eq] at hf
  obtain ⟨s, hs, rest⟩ := hf
  rw [hw, wall, decide_eq_true_eq]
  exact ⟨s, h hs, rest⟩

omit [NeZero M] in
private theorem extra {v w : Tile M} (h : Near (4 * r) v w) : Near (4 * r + 1) v w := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨a, b, by omega, by omega, e⟩

/-- At either side of an axis cut, the parent clearance excludes reflected slits from
the whole separation collar of the retained ones. -/
theorem Separated.double_axis (hs : Separated r S) (hw : D.wall = wall S) (h : T ⊆ S)
    (he : Even M) {axis : Bool} (hc : D.Clear r axis k) (keep : Bool)
    (hp : ∀ f, wall T f → (Half axis k f.1 ↔ keep)) :
    DoubleSeparated r T (mirror axis k) := by
  refine (hs.subset h).double (.axis axis k) (mirror_mirror axis k) ?_
    (fun f ↦ Half axis k f.1 ↔ keep) ?_ ?_
  · intro f g hn
    rw [mirror_eq, mirror_eq]
    exact near_mirrorTile axis k hn
  · intro f hf
    rw [mirror_eq, half_mirrorTile he]
    simp [hf]
  intro f hf g hn
  refine (half_iff_of_near ?_ hn).trans (hp f hf)
  intro u hu hnear
  exact Bool.false_ne_true ((hc.flag f u hu (extra hnear)).1.symm.trans (parent_wall hw h hf))

/-- A diagonal band with the two periodic clearances in `BandClear` works for either
exterior product, with no change in the slit scale. -/
theorem Separated.double_diagonal (hs : Separated r S) (hw : D.wall = wall S) (h : T ⊆ S)
    {lower : Bool} (hc : BandClear k lower r D) (hp : ∀ f, wall T f → bandHalf k lower f) :
    DoubleSeparated r T (diagFlag k) := by
  refine (hs.subset h).double (.diagonal k) (diagFlag_involutive k) ?_
    (bandHalf k lower) (bandHalf_apart k lower) ?_
  · exact fun _ _ hn ↦ near_diagCorner k hn
  exact fun f hf g hn ↦ hc.ball (.inl (parent_wall hw h hf)) (hp f hf) (extra hn)

end StatMech.Tiles.Diagram.WallInterval
