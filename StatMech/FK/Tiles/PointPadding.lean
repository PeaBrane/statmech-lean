module

public import StatMech.FK.Tiles.CheckerNetwork
public import StatMech.FK.Tiles.PointShells
public import StatMech.FK.Tiles.ScreenCluster
public import Mathlib.Data.Int.Interval

/-!
# A buffer around the switches used at a distant point

The support fits strictly inside a square of side `2r`. All checker loops meeting the point
box agree with those in the empty diagram, even with arbitrary caps farther away. Closing
the outermost layer of the square therefore screens the support from the exterior.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M r : ℕ} {t u v : Tile M}

/-- The tiles with lower left corners in the half-open square `[-r,r)²` relative to `v`. -/
def pointSquare (r : ℕ) (v : Tile M) : Finset (Tile M) :=
  ((Ico (-(r : ℤ)) r) ×ˢ (Ico (-(r : ℤ)) r)).image fun p ↦ move v p.1 p.2

theorem mem_pointSquare :
    t ∈ pointSquare r v ↔ ∃ x y : ℤ, -↑r ≤ x ∧ x < ↑r ∧ -↑r ≤ y ∧ y < ↑r ∧ t = move v x y := by
  simp only [pointSquare, mem_image, mem_product, mem_Ico]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, e⟩
    exact ⟨x, y, h₁, h₂, h₃, h₄, e.symm⟩
  rintro ⟨x, y, h₁, h₂, h₃, h₄, e⟩
  exact ⟨(x, y), ⟨⟨h₁, h₂⟩, h₃, h₄⟩, e.symm⟩

private theorem pointSquare_inner : pointSquare (r - 1) v ⊆ pointSquare r v := by
  intro t ht
  obtain ⟨x, y, h₁, h₂, h₃, h₄, e⟩ := mem_pointSquare.mp ht
  exact mem_pointSquare.mpr ⟨x, y, by omega, by omega, by omega, by omega, e⟩

private theorem card_pointSquare (h : 6 * r < M) (v : Tile M) :
    #(pointSquare r v) = (2 * r) ^ 2 := by
  have size : #(Ico (-(r : ℤ)) r) = 2 * r := by rw [Int.card_Ico]; omega
  rw [pointSquare, card_image_of_injOn, card_product, size, pow_two]
  apply (PassagePatch.square_embedded h v).mono
  intro p hp
  simp only [mem_coe, mem_product, mem_Ico] at hp
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

/-- The width-one ring has at most 276 switches at scales `1 ≤ r ≤ 35`. -/
theorem point_ring_card (h : 16 * r ≤ M) (hr : 0 < r) (v : Tile M) :
    #(pointSquare r v \ pointSquare (r - 1) v) = 8 * r - 4 := by
  rw [card_sdiff_of_subset pointSquare_inner, card_pointSquare (by omega),
    card_pointSquare (by omega)]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, show 8 * (s + 1) - 4 = 8 * s + 4 by omega]
  exact Nat.sub_eq_of_eq_add (by rw [Nat.succ_eq_add_one]; ring)

variable [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {f g : Flag M}

theorem pointSquare_subset_box (hr : 0 < r) : pointSquare r v ⊆ pointBox r v := by
  intro t ht
  obtain ⟨x, y, h₁, h₂, h₃, h₄, e⟩ := mem_pointSquare.mp ht
  exact mem_filter.mpr ⟨mem_univ _, x, y, by rw [abs_le]; omega, by rw [abs_le]; omega, e⟩

/-- Every contributing strand has a tile west of the point and both tiles at an east-ray
crossing. Its strict diameter bound thus leaves a full layer on all four sides. -/
theorem point_support_window (hD : D.Regular r) (hv : D.Point v)
    (ht : t ∈ D.siteSupport r (.inr v)) :
    ∃ x y : ℤ, 1 - ↑r ≤ x ∧ x ≤ ↑r - 2 ∧ 1 - ↑r ≤ y ∧ y ≤ ↑r - 2 ∧ t = move v x y := by
  rw [siteSupport] at ht
  obtain ⟨σ, S, hS, ha, f, hf, rfl⟩ := (mem_filter.mp ht).2
  obtain ⟨-, x, y, hx, hy, e⟩ := ha.2.1 f hf
  have hr := hD.pos
  have hM := hD.size
  have close (g : Flag M) (hg : g ∈ S) (a b : ℤ) (ha' : |a| ≤ r) (hb : |b| ≤ r)
      (eg : g.1 = move v a b) : |x - a| < r ∧ |y - b| < r := by
    obtain ⟨i, j, hi, hj, eq⟩ := ha.1 g hg f hf
    rw [e, eg] at eq
    have ep : place (v, 3) (x, y) = move (place (v, 3) (a, b)) i j := by
      rw [place_abs, place_abs]
      exact eq
    rw [abs_le] at hx hy ha' hb
    exact place_near ep hi hj (by simp only; rw [← le_sub_iff_add_le, abs_le]; omega)
      (by simp only; rw [← le_sub_iff_add_le, abs_le]; omega)
  obtain ⟨k, hk⟩ := card_pos.mp ha.2.2.pos
  obtain ⟨hk, hk'⟩ := mem_filter.mp hk
  have hk := mem_range.mp hk
  have hk₀ : |(k : ℤ)| ≤ r := by rw [abs_le]; omega
  have south := close _ hk' k (-1) hk₀ (by rw [abs_le]; omega) rfl
  have hn := opp_mem hS hk' (ha.2.1 _ hk').1
  have north := close _ hn k 0 hk₀ (by simp) (by simp [opp, move, dir])
  obtain ⟨g, hg, a, b, hw, ha', hb, eg⟩ := ha.west hS hD hv
  have west := close g hg a b ha' hb eg
  simp only [abs_lt] at south north west
  exact ⟨x, y, by omega, by omega, by omega, by omega, e⟩

theorem point_support_subset (hD : D.Regular r) (hv : D.Point v) :
    D.siteSupport r (.inr v) ⊆ pointSquare (r - 1) v := by
  intro t ht
  obtain ⟨x, y, h₁, h₂, h₃, h₄, e⟩ := point_support_window hD hv ht
  exact mem_pointSquare.mpr ⟨x, y, by omega, by omega, by omega, by omega, e⟩

omit [NeZero M] in
private theorem empty_caps : (empty M).Caps id := by constructor <;> simp [empty]

private theorem checker_incident (h : Even M) (f : Flag M) :
    let z := ((checkerVertexEquiv h).symm ((empty M).port id (checker h 0) f)).val
    (f.1.1 = z.1 ∨ f.1.1 + 1 = z.1) ∧ (f.1.2 = z.2 ∨ f.1.2 + 1 = z.2) := by
  obtain ⟨t, i⟩ := f
  apply (checkerNetwork_incident_iff h t _).mp
  have sides : ∀ j : Fin 4, j = 0 ∨ j = 2 ∨ partner (checker h 0 t) j = 0 ∨
      partner (checker h 0 t) j = 2 := by
    cases checker h 0 t <;> decide
  have e := congrArg (checkerVertexEquiv h).symm
    (port_pass (fun _ ↦ rfl) empty_caps (checker h 0) (t, i))
  simp only [pass] at e
  rcases sides i with rfl | rfl | hi | hi
  · exact .inl rfl
  · exact .inr rfl
  · rw [hi] at e
    exact .inl e.symm
  · rw [hi] at e
    exact .inr e.symm

omit [NeZero M] in
private theorem touching_coord {x y z : ZMod M} (hx : x = z ∨ x + 1 = z)
    (hy : y = z ∨ y + 1 = z) : ∃ a : ℤ, |a| ≤ 1 ∧ y = x + (a : ZMod M) := by
  rcases hx with hx | hx <;> rw [← hx] at hy <;> rcases hy with hy | hy
  · exact ⟨0, by decide, by simpa using hy⟩
  · exact ⟨-1, by decide, by rw [← hy]; simp⟩
  · exact ⟨1, by decide, by simpa using hy⟩
  · exact ⟨0, by decide, by simpa using hy⟩

private theorem checker_near (h : Even M)
    (e : (empty M).port id (checker h 0) f = (empty M).port id (checker h 0) g) :
    Near 1 f.1 g.1 := by
  have hf := checker_incident h f
  have hg := checker_incident h g
  rw [e] at hf
  obtain ⟨a, ha, ea⟩ := touching_coord hf.1 hg.1
  obtain ⟨b, hb, eb⟩ := touching_coord hf.2 hg.2
  exact ⟨a, b, by simpa using ha, by simpa using hb, Prod.ext ea eb⟩

/-- At a flag inside the point box the entire reference loop agrees with the empty model.
The second flag can be anywhere on the torus. -/
theorem point_port_eq_iff (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hf : f.1 ∈ pointBox r v) :
    D.port cap (checker hD.even 0) f = D.port cap (checker hD.even 0) g ↔
      (empty M).port id (checker hD.even 0) f = (empty M).port id (checker hD.even 0) g := by
  let σ := checker hD.even 0
  have step (a b : Flag M) (ha : Relation.ReflTransGen ((empty M).CapLink id σ) f a) :
      D.CapLink cap σ a b ↔ (empty M).CapLink id σ a b := by
    have eq := (port_eq_iff (fun _ ↦ rfl) empty_caps).mpr (mem_loopOf.mpr ha)
    obtain ⟨x, y, hx, hy, e⟩ := near_add (near_of_pointBox hf) (checker_near hD.even eq)
    have := hD.pos
    rw [abs_le] at hx hy
    have hw := (hD.point_wall v a hv x y (by omega) (by omega) (by omega) (by omega) e).1
    simp [CapLink, Link, hw, empty]
  rw [port_eq_iff hD.wall_opp hc, port_eq_iff (fun _ ↦ rfl) empty_caps, mem_loopOf, mem_loopOf]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ link ih => exact ih.tail ((step _ _ ih).mp link)
  intro h
  induction h with
  | refl => exact .refl
  | tail ha link ih => exact ih.tail ((step _ _ ha).mpr link)

/-- Two tiles sharing a reference vertex are at distance at most one whenever the first
tile is in the point box, independently of distant cap identifications. -/
theorem point_near_of_port_eq (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hf : f.1 ∈ pointBox r v)
    (e : D.port cap (checker hD.even 0) f = D.port cap (checker hD.even 0) g) :
    Near 1 f.1 g.1 :=
  checker_near hD.even ((point_port_eq_iff hD hv hc hf).mp e)

open Occupation

private theorem pointSquare_of_bondEnd (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    {z : D.Loop cap (checker hD.even 0)}
    (hz : z ∈ bondEnds (D.network cap (checker hD.even 0)) (pointSquare (r - 1) v))
    (hu : z = (D.network cap (checker hD.even 0)).src u ∨
      z = (D.network cap (checker hD.even 0)).dst u) : u ∈ pointSquare r v := by
  obtain ⟨t, ht, he⟩ := hz
  have ht' := pointSquare_subset_box hD.pos (pointSquare_inner ht)
  have shared (i j : Fin 4) (e : D.port cap (checker hD.even 0) (t, i) =
      D.port cap (checker hD.even 0) (u, j)) : Near 1 t u :=
    point_near_of_port_eq hD hv hc ht' e
  have hn : Near 1 t u := by
    rcases he with he | he <;> rcases hu with hu | hu
    · exact shared 0 0 (he.symm.trans hu)
    · exact shared 0 2 (he.symm.trans hu)
    · exact shared 2 0 (he.symm.trans hu)
    · exact shared 2 2 (he.symm.trans hu)
  obtain ⟨a, b, ha, hb, rfl⟩ := hn
  obtain ⟨x, y, h₁, h₂, h₃, h₄, rfl⟩ := mem_pointSquare.mp ht
  rw [abs_le] at ha hb
  exact mem_pointSquare.mpr ⟨x + a, y + b, by omega, by omega, by omega, by omega,
    by simp [move, add_assoc]⟩

/-- Even paths of length zero cannot join the point support to the exterior. -/
theorem point_bondEnds_disjoint (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap) :
    Disjoint (bondEnds (D.network cap (checker hD.even 0)) (D.siteSupport r (.inr v)))
      (bondEnds (D.network cap (checker hD.even 0)) (pointBox r v)ᶜ) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨t, ht, he⟩ ⟨u, hu, he'⟩
  exact mem_compl.mp hu (pointSquare_subset_box hD.pos
    (pointSquare_of_bondEnd hD hv hc (z := z) ⟨t, point_support_subset hD hv ht, he⟩ he'))

/-- All the switches in the ring are free under the inner and outer trace constraints. -/
theorem point_ring_disjoint (hD : D.Regular r) (hv : D.Point v) :
    Disjoint (D.siteSupport r (.inr v) ∪ (pointBox r v)ᶜ)
      (pointSquare r v \ pointSquare (r - 1) v) := by
  refine disjoint_left.mpr fun t ht h ↦ ?_
  obtain ⟨hin, hout⟩ := mem_sdiff.mp h
  rcases mem_union.mp ht with hi | ho
  · exact hout (point_support_subset hD hv hi)
  · exact mem_compl.mp ho (pointSquare_subset_box hD.pos hin)

/-- Closing just the width-one ring screens the point, regardless of all other switches. -/
theorem point_screened_of_ring (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    {A : Finset (Tile M)} (hA : Disjoint A (pointSquare r v \ pointSquare (r - 1) v)) :
    screened (D.network cap (checker hD.even 0)) (D.siteSupport r (.inr v)) (pointBox r v)ᶜ A := by
  let G := D.network cap (checker hD.even 0)
  let U := bondEnds G (pointSquare (r - 1) v)
  have outside (e) (he : e ∉ pointSquare r v) : G.src e ∉ U ∧ G.dst e ∉ U :=
    ⟨fun h ↦ he (pointSquare_of_bondEnd hD hv hc h (.inl rfl)),
      fun h ↦ he (pointSquare_of_bondEnd hD hv hc h (.inr rfl))⟩
  have compat : G.Compatible A (fun z ↦ z ∈ U) := by
    intro e he
    by_cases hin : e ∈ pointSquare (r - 1) v
    · exact propext (iff_of_true ⟨e, hin, .inl rfl⟩ ⟨e, hin, .inr rfl⟩)
    have ho := outside e fun h ↦ disjoint_left.mp hA he (mem_sdiff.mpr ⟨h, hin⟩)
    exact propext (iff_of_false ho.1 ho.2)
  intro i hi o ho hio
  have hu : G.src i ∈ U := ⟨i, point_support_subset hD hv hi, .inl rfl⟩
  exact (outside o fun h ↦ mem_compl.mp ho (pointSquare_subset_box hD.pos h)).1
    ((G.eq_of_compatible A compat hio).mp hu)

/-- Opening precisely the two tested sets realizes a screened configuration in the upper
corner of the occupation table. This is a finite witness without a probability estimate. -/
theorem point_screened_closed_middle (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap) :
    let I := D.siteSupport r (.inr v)
    let O := (pointBox r v)ᶜ
    I ∪ O ∈ cell I O univ univ ∧ screened (D.network cap (checker hD.even 0)) I O (I ∪ O) := by
  refine ⟨?_, point_screened_of_ring hD hv hc (point_ring_disjoint hD hv)⟩
  simp [cell]

end StatMech.Tiles.Diagram
