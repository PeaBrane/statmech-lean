module

public import StatMech.FK.Tiles.DiamondNet
import StatMech.FK.Tiles.PatchGrid

/-!
# Bonds in a checker annulus

Each east or north bond uses a distinct tile of the collar, even on the two rims.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.DiamondCover
open Diagram ThreeState.SquareBox

private theorem bond_touches {n : ℕ} (c : ℤ × ℤ) (e : RingBond n) :
    Touches (label (embed c e.val.1.val) (embed c e.val.2.val)) (embed c e.val.1.val) := by
  apply Adj.touches
  have h := e.property
  unfold Forward at h
  rw [Adj, abs_eq_max_neg, abs_eq_max_neg]
  omega

-- The first coordinate always increases. The second decreases only on a north bond.
private theorem label_forward {c x y : ℤ × ℤ} (h : Forward x y) :
    label (embed c x) (embed c y) = (c.1 + x.1 + x.2, c.2 + x.1 - y.2) := by
  unfold Forward at h
  apply Prod.ext <;> simp only [label, embed] <;> omega

private theorem label_inj {c x y z w : ℤ × ℤ} (hxy : Forward x y) (hzw : Forward z w)
    (h : label (embed c x) (embed c y) = label (embed c z) (embed c w)) :
    x = z ∧ y = w := by
  rw [label_forward hxy, label_forward hzw, Prod.mk.injEq] at h
  unfold Forward at hxy hzw
  constructor <;> apply Prod.ext <;> omega

/-- Distinct bonds of the induced annulus remain distinct after reduction to the torus. -/
theorem chart_inj {M r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M} {c : ℤ × ℤ}
    (hr : 36 ≤ r) (hD : D.Regular r) (hz : c ∈ centers r (colour hD.even (v, 0))) :
    Function.Injective (chartBond v c (scale r)) := by
  have small (e : RingBond (scale r)) :
      radius (label (embed c e.val.1.val) (embed c e.val.2.val)) ≤ 3 * r := by
    have := (fits hr hz (mem_annulus.mp e.val.1.property).2).2
    have := (bond_touches c e).radii.2
    omega
  intro e f h
  have hM := hD.size
  have he := PassagePatch.square_embedded (s := r) (by omega) v
    (max_le_iff.mp (small e)) (max_le_iff.mp (small f)) h
  obtain ⟨hx, hy⟩ := label_inj e.property f.property he
  exact Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

/-- Every represented bond lies between the support of the point factor and the exterior. -/
theorem chart_disjoint {M r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M} {c : ℤ × ℤ}
    (hr : 36 ≤ r) (hD : D.Regular r) (hz : c ∈ centers r (colour hD.even (v, 0))) :
    Disjoint (D.siteSupport r (.inr v) ∪ (siteBox r (.inr v))ᶜ)
      (univ.image (chartBond v c (scale r))) := by
  refine disjoint_left.mpr fun t ht hi ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_image.mp hi
  obtain ⟨hin, hout⟩ := tile_fits hr hD hz (mem_annulus.mp e.val.1.property).2 (bond_touches c e) v
  exact (mem_union.mp ht).elim hout fun h ↦ mem_compl.mp h hin

/-- The same windows work for any inner reading of radius at most r,
including the switches in a point cutoff at the original insertion. -/
theorem chart_disjoint_of_near {M r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M}
    {c : ℤ × ℤ} {I : Finset (Tile M)} (near : ∀ t ∈ I, Near r v t)
    (hr : 36 ≤ r) (hD : D.Regular r) (hz : c ∈ centers r (colour hD.even (v, 0))) :
    Disjoint (I ∪ (siteBox r (.inr v))ᶜ) (univ.image (chartBond v c (scale r))) := by
  refine disjoint_left.mpr fun t ht hi ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_image.mp hi
  have touch := bond_touches c e
  have bound := (mem_annulus.mp e.val.1.property).2
  have hbox := (tile_fits hr hD hz bound touch v).1
  obtain ⟨x, y, hx, hy, ht'⟩ := near _ ((mem_union.mp ht).resolve_right
    (fun h ↦ mem_compl.mp h hbox))
  let t := label (embed c e.val.1.val) (embed c e.val.2.val)
  obtain ⟨h₁, h₂⟩ := fits hr hz bound
  have small : (r : ℤ) + 1 ≤ radius t ∧ radius t ≤ 3 * r := by
    obtain ⟨a, b⟩ := touch.radii
    dsimp only [t]
    omega
  have hm := hD.size
  have eq : t = (x, y) := PassagePatch.square_embedded (s := r) (by omega) v
    (max_le_iff.mp small.2) (show |x| ≤ 3 * (r : ℤ) ∧ |y| ≤ 3 * (r : ℤ) by omega) ht'
  have low := small.1
  rw [eq] at low
  have high : radius (x, y) ≤ r := max_le hx hy
  omega

end StatMech.Tiles.DiamondCover
