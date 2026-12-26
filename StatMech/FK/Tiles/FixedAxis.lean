module

public import StatMech.FK.Tiles.ChartLifts
public import StatMech.FK.Tiles.LiftSeams

/-!
# Fixed planar data under axis cuts

At fixed mesh a mirror projects exactly on every even torus. For a join the choice of
parent stabilizes simultaneously on the two finite supports, including squares next to
the cut. No compatibility between the two parents is needed for this data statement.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace.FixedData
open Diagram Diagram.Seam

private def mirrorPort (a : Bool) (c : ℤ) (p : Port) : Port :=
  (reflectTile a c p.1, flipDir a p.2)

private theorem proj_mirrorPort {M : ℕ} (he : Even M) (a low : Bool) (c : ℤ) (p : Port) :
    proj M (mirrorPort a c p) = mirror a (key M low c) (proj M p) := by
  rw [mirror_eq]
  exact Prod.ext (mirrorTile_lift he a low c p.1).symm rfl

private theorem reflect_image {L : ℕ → ℕ} {D : ∀ j, Diagram (L j)} {S : Finset Port}
    (h : FixedData D S) (he : ∀ j, Even (L j))
    (a low : Bool) (c : ℤ) :
    FixedData (fun j ↦ (D j).reflect a (key (L j) low c)) (S.image (mirrorPort a c)) := by
  constructor
  · filter_upwards [h.support] with j hj v hv
    have hout : mirror a (key (L j) low c) v ∉ flags (L j) S := by
      intro hm
      obtain ⟨p, hp, e⟩ := mem_image.mp hm
      apply hv
      refine mem_image.mpr ⟨mirrorPort a c p, mem_image_of_mem _ hp, ?_⟩
      rw [proj_mirrorPort (he j) a low, e, mirror_mirror]
    obtain ⟨hw, hm, hs⟩ := hj _ hout
    exact ⟨hw, by simp only [Diagram.reflect, hm, Option.map_none], hs⟩
  filter_upwards [h.agree] with k hk
  filter_upwards [hk] with j hj p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  obtain ⟨hw, hb, hh, hs, hm⟩ := hj q hq
  rw [proj_mirrorPort (he k) a low, proj_mirrorPort (he j) a low]
  constructor <;> simp only [Diagram.reflect, mirror_mirror, hm] <;> assumption

/-- A diagram and its reflection across an integer line can use a common fixed support
consisting of the original ports and their mirror images. -/
theorem axisReflect {L : ℕ → ℕ} [∀ j, NeZero (L j)] {D : ∀ j, Diagram (L j)} {S : Finset Port}
    (h : FixedData D S) (hg : Tendsto L atTop atTop) (he : ∀ j, Even (L j))
    (a low : Bool) (c : ℤ) :
    ∃ F, FixedData (fun j ↦ (D j).reflect a (key (L j) low c)) F :=
  ⟨S ∪ S.image (mirrorPort a c), (reflect_image h he a low c).mono hg subset_union_right⟩

variable {L : ℕ → ℕ} [∀ j, NeZero (L j)] {D E : ∀ j, Diagram (L j)} {S U : Finset Port}

private theorem eventually_half (hg : Tendsto L atTop atTop) (he : ∀ j, Even (L j))
    (a low : Bool) (c : ℤ) (F : Finset Port) :
    ∀ᶠ j in atTop, ∀ p ∈ F, Half a (key (L j) low c) (proj (L j) p).1 ↔
      if low then normal a p.1 < c else c ≤ normal a p.1 := by
  refine (eventually_all_finset F).mpr fun p _ ↦ ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (2 * ((normal a p.1 - c).natAbs + 1)))]
    with j hj
  apply half_iff (he j) low
  · cases a <;> rfl
  · omega
  · omega

/-- A fixed cut joins two fixed diagrams on a common growing sequence of even tori.
The support can be taken to be the union of the two original sets of ports. -/
theorem axisJoin (h : FixedData D S) (f : FixedData E U) (hg : Tendsto L atTop atTop)
    (he : ∀ j, Even (L j)) (a low : Bool) (c : ℤ) :
    ∃ F, FixedData (fun j ↦ Diagram.join a (key (L j) low c) (D j) (E j)) F := by
  have hd : FixedData D (S ∪ U) := h.mono hg subset_union_left
  have hf : FixedData E (S ∪ U) := f.mono hg subset_union_right
  refine ⟨S ∪ U, ?_, ?_⟩
  · filter_upwards [hd.support, hf.support] with j jd jf v hv
    obtain ⟨dw, dm, ds⟩ := jd v hv
    obtain ⟨ew, em, es⟩ := jf v hv
    simp [Diagram.join, dw, dm, ds, ew, em, es]
  have ha := eventually_half hg he a low c (S ∪ U)
  filter_upwards [ha, hd.agree, hf.agree] with k hk kd kf
  filter_upwards [ha, kd, kf] with j hj jd jf p hp
  have eq := (hk p hp).trans (hj p hp).symm
  by_cases hx : Half a (key (L k) low c) (proj (L k) p).1
  · obtain ⟨dw, db, dh, ds, dm⟩ := jd p hp
    constructor <;> simp only [Diagram.join, ite_eq_left hx, ite_eq_left (eq.mp hx)] <;> assumption
  · obtain ⟨ew, eb, eh, es, em⟩ := jf p hp
    constructor <;> simp only [Diagram.join, ite_eq_right hx, ite_eq_right (mt eq.mpr hx)] <;>
      assumption

end StatMech.Tiles.PlaneTrace.FixedData
