module

public import StatMech.FK.Tiles.ArcTurning
public import StatMech.FK.Tiles.Mirror
import Mathlib.Tactic.FinCases

/-!
# Mirror images of regular tile diagrams

* `Diagram.point_reflect`, `Diagram.mark_reflect`: distant points and marks of a mirror image.
* `Diagram.Regular.reflect`: the mirror image of a regular diagram is regular.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

variable (axis : Bool) (k : ZMod M)

/-! ### Mirror images of tiles, lines and corners -/

theorem near_mirrorTile {R : ℕ} {t u : Tile M} (h : Near R t u) :
    Near R (mirrorTile axis k t) (mirrorTile axis k u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  cases axis
  · exact ⟨-a, b, by rwa [abs_neg], hb, Prod.ext (by simp [mirrorTile, move]; ring) rfl⟩
  · exact ⟨a, -b, ha, by rwa [abs_neg], Prod.ext rfl (by simp [mirrorTile, move]; ring)⟩

theorem mirror_along (f : Flag M) (x : ℤ) :
    mirror axis k (along f x) = along (mirror axis k f) (-x) := by
  obtain ⟨⟨u, w⟩, d⟩ := f
  cases axis <;> fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [mirror, along, move, dir] <;> ring

theorem mirror_stem (f : Flag M) :
    mirror axis k (stem f) = opp (stem (along (mirror axis k f) (-1))) := by
  obtain ⟨⟨u, w⟩, d⟩ := f
  cases axis <;> fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [mirror, stem, along, opp, move, dir] <;> ring

/-- The mirror image of a corner. -/
def mirrorCorner (v : Tile M) : Tile M := if axis then (v.1, 2 * k - v.2) else (2 * k - v.1, v.2)

theorem mirrorCorner_mirrorCorner (v : Tile M) :
    mirrorCorner axis k (mirrorCorner axis k v) = v := by
  cases axis <;> simp [mirrorCorner]

theorem near_mirrorCorner {R : ℕ} {t u : Tile M} (h : Near R t u) :
    Near R (mirrorCorner axis k t) (mirrorCorner axis k u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  cases axis
  · exact ⟨-a, b, by rwa [abs_neg], hb, Prod.ext (by simp [mirrorCorner, move]; ring) rfl⟩
  · exact ⟨a, -b, ha, by rwa [abs_neg], Prod.ext rfl (by simp [mirrorCorner, move]; ring)⟩

theorem mirror_sideAt (v : Tile M) (a : Fin 4) :
    mirror axis k (sideAt v a) = opp (sideAt (mirrorCorner axis k v) (flipDir axis a)) := by
  obtain ⟨x, y⟩ := v
  cases axis <;> fin_cases a <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [mirror, sideAt, mirrorCorner, flipDir, opp, move, dir] <;> ring

variable {lam : ℝ} {r : ℕ} {D : Diagram M}

/-! ### Marks and distant points of a mirror image -/

theorem mark_reflect (f : Flag M) :
    (D.reflect axis k).Mark f ↔ D.Mark (along (mirror axis k f) (-1)) := by
  simp only [Mark, Diagram.reflect, mirror_along, along_add, neg_add_cancel, along_zero]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩⟩

theorem charge_reflect (hD : ∀ f, D.string (opp f) = -D.string f) (v : Tile M) :
    (D.reflect axis k).charge v = -D.charge (mirrorCorner axis k v) := by
  simp only [charge, Diagram.reflect, mirror_sideAt, hD, Finset.sum_neg_distrib, neg_inj]
  cases axis <;> simp only [Fin.sum_univ_four, flipDir] <;> simp <;> ring

theorem point_reflect (hD : ∀ f, D.string (opp f) = -D.string f)
    (hw : ∀ f, D.wall (opp f) = D.wall f) (hs : ∀ f, D.source (opp f) = D.source f) (v : Tile M) :
    (D.reflect axis k).Point v ↔ D.Point (mirrorCorner axis k v) := by
  rw [Point, Point, charge_reflect axis k hD, neg_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  simp only [Diagram.reflect, mirror_sideAt, hw, hs, Option.map_eq_none_iff]
  exact ⟨fun h a ↦ by simpa [flipDir_flipDir] using h (flipDir axis a), fun h a ↦ h _⟩

/-! ### The mirror image of a regular diagram -/

/-- **The mirror image of a regular diagram is regular.** -/
theorem Regular.reflect (hD : D.Regular r) : (D.reflect axis k).Regular r where
  even := hD.even
  size := hD.size
  pos := hD.pos
  wall_opp f := by simp only [Diagram.reflect, mirror_opp, hD.wall_opp]
  source_opp f := by simp only [Diagram.reflect, mirror_opp, hD.source_opp]
  string_opp f := by simp only [Diagram.reflect, mirror_opp, hD.string_opp]
  string_wall f := hD.string_wall _
  string_source f h := hD.string_source _ fun h' ↦ h (by simp only [Diagram.reflect, h',
    Option.map_none])
  straight f g hf hg hn := by
    obtain ⟨x, hx, h⟩ := hD.straight _ _ hf hg (by
      rw [mirror_eq, mirror_eq]; exact near_mirrorTile axis k hn)
    refine ⟨-x, by rwa [abs_neg], h.imp (fun h ↦ ?_) fun h ↦ ?_⟩ <;>
      rw [← mirror_mirror axis k g, h] <;> simp only [mirror_opp, mirror_along, mirror_mirror]
  long f hf := by
    simp only [Diagram.reflect, mirror_along, neg_neg]
    exact (hD.long _ hf).symm
  gap f hf s hs h x h₁ hx := by
    simp only [Diagram.reflect, mirror_along] at h ⊢
    rw [← neg_mul]
    refine hD.gap _ hf (-s) ?_ h x h₁ hx
    rcases mem_insert.1 hs with rfl | hs
    · simp
    · rw [mem_singleton.1 hs]; simp
  flat f hf hf' hm := by
    rw [mark_reflect] at hm
    simp only [Diagram.reflect, mirror_along, mirror_stem, hD.string_opp, neg_eq_zero] at hf hf' ⊢
    have := hD.flat _ hf' (by rwa [along_add, neg_add_cancel, along_zero]) hm
    rw [along_add, neg_add_cancel, along_zero] at this
    exact ⟨this.1.symm, this.2⟩
  tip f hf h := by
    simp only [Diagram.reflect, mirror_along, mirror_opp, neg_neg] at hf h ⊢
    exact hD.tip _ hf h.symm
  mark_tip f hf x h₁ h₂ := by
    rw [mark_reflect] at hf
    have := hD.mark_tip _ hf (1 - x) (by omega) (by omega)
    rw [along_add] at this
    simp only [Diagram.reflect, mirror_along]
    rwa [show -x = -1 + (1 - x) by ring]
  mark_mark f hf x h₀ hx := by
    rw [mark_reflect] at hf ⊢
    have := hD.mark_mark _ hf (-x) (neg_ne_zero.2 h₀) (by rwa [abs_neg])
    rw [along_add] at this
    rwa [mirror_along, along_add, add_comm]
  ends v hv := by
    rw [charge_reflect axis k hD.string_opp, neg_ne_zero] at hv
    rcases hD.ends _ hv with h | ⟨f, hf, h⟩ | ⟨a, h⟩
    · exact .inl ((point_reflect axis k hD.string_opp hD.wall_opp hD.source_opp v).2 h)
    · have e : along (mirror axis k (mirror axis k (along f 1))) (-1) = f := by
        rw [mirror_mirror, along_add, add_neg_cancel, along_zero]
      refine .inr (.inl ⟨mirror axis k (along f 1), ?_, ?_⟩)
      · rwa [mark_reflect, e]
      · have e₂ : ∀ d : Fin 4, flipDir axis (flipDir axis d + 2) = d + 2 := by
          cases axis <;> decide
        have e₃ : (mirror axis k (along f 1)).2 = flipDir axis f.2 := by rw [mirror_eq]; rfl
        rw [← mirror_mirror axis k (stem _), mirror_stem, e, h, ← mirror_mirror axis k (sideAt v _),
          mirror_sideAt, e₃, e₂]
    · refine .inr (.inr ⟨flipDir axis a, fun h' ↦ h ?_⟩)
      simpa only [Diagram.reflect, mirror_sideAt, flipDir_flipDir, hD.source_opp,
        Option.map_eq_none_iff] using h'
  source_far f g hf hn := by
    have hf' : D.source (mirror axis k f) ≠ none := fun h ↦ hf (by
      simp only [Diagram.reflect, h, Option.map_none])
    obtain ⟨h₁, h₂⟩ := hD.source_far _ (mirror axis k g) hf' (by
      rw [mirror_eq, mirror_eq]; exact near_mirrorTile axis k hn)
    refine ⟨h₁, fun h ↦ (h₂ fun h' ↦ h (by simp only [Diagram.reflect, h', Option.map_none])).imp
      (fun h ↦ ?_) fun h ↦ ?_⟩ <;>
      rw [← mirror_mirror axis k g, h] <;> simp only [mirror_opp, mirror_mirror]
  point_wall v g hv a b h₁ h₂ h₃ h₄ e := by
    rw [point_reflect axis k hD.string_opp hD.wall_opp hD.source_opp] at hv
    have key : D.wall (mirror axis k g) = false ∧ D.source (mirror axis k g) = none := by
      cases axis
      · refine hD.point_wall _ _ hv (-1 - a) b (by omega) (by omega) h₃ h₄ ?_
        rw [mirror_eq, e]
        exact Prod.ext (by simp [mirrorTile, mirrorCorner, move]; ring) rfl
      · refine hD.point_wall _ _ hv a (-1 - b) h₁ h₂ (by omega) (by omega) ?_
        rw [mirror_eq, e]
        exact Prod.ext rfl (by simp [mirrorTile, mirrorCorner, move]; ring)
    exact ⟨key.1, by simp only [Diagram.reflect, key.2, Option.map_none]⟩
  point_point v w hv hw hn := by
    rw [point_reflect axis k hD.string_opp hD.wall_opp hD.source_opp] at hv hw
    have := hD.point_point _ _ hv hw (near_mirrorCorner axis k hn)
    rw [← mirrorCorner_mirrorCorner axis k v, this, mirrorCorner_mirrorCorner]

end Diagram
end StatMech.Tiles
