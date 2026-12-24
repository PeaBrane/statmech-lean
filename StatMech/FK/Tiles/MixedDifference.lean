module

public import StatMech.FK.Tiles.Geometry

/-!
# The power saving for mixed differences, from the geometry

* `Diagram.Geometry`: the wires, strings and paths of the note. All conditions are on the diagram
  without marked steps and on the two paths.
* `Diagram.stencil_le_of_geometry`: a mixed difference of two primitives is at most
  `n ^ (-2 - c₀ / 4)` times its normalisation, for tile diagrams on a torus. This is Corollary 2 of
  [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).

The hypotheses `Inputs` are results of the preprint *Square-lattice FK interfaces and nested loops
for `1 ≤ q < 4`*. They are assumed and not proved. Nothing here proves the loop theorem of the
preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

/-- **The geometry.** `D` has no marked step. Its marks are `p`, `b`, `d₀` and `c`, with two banks
each, and `f` and `g` are the banks of `p`. The first path leaves `p` at `f` and the second one at
`g`. The strings at `p` are not complete in `D`. -/
structure Geometry (lam : ℝ) (J r : ℕ) (D : Diagram M) (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ)
    (b : ℤ) (f g : Flag M) : Prop where
  regular : D.Regular r
  source : ∀ h, D.source h = none
  banks : f ≠ g
  /-- The drop at `p` is `-s`, with `s = π / (2 lam) - 1 / 2`. -/
  drop_left : D.drop lam f = -(π / (2 * lam) - 1 / 2)
  drop_right : D.drop lam g = -(π / (2 * lam) - 1 / 2)
  /-- The last two steps of each path are far from the walls and from the distant points. -/
  left : ∀ e i : Fin 2, D.Leaves r v (l ++ List.replicate i (a e)) (a e) f
  right : ∀ j : Fin 2, D.Leaves r v (m ++ List.replicate j b) b g
  /-- The last two steps of the one path are far from those of the other. -/
  apart : ∀ e i j : Fin 2, Apart r v (l ++ List.replicate i (a e)) (a e)
    (m ++ List.replicate j b) b
  marks : #{h | D.Mark h} = 8
  /-- The marks `b` and `d₀`. -/
  marks_s : D.markCount lam 1 0 = 4
  /-- The mark `c`. -/
  marks_t : D.markCount lam 1 (2 * cos lam) = 2
  points : #{w | D.Point w} ≤ J
  charge_pos : ∀ w, D.Point w → 0 < D.charge w

/-- **The power saving for the mixed difference, from the geometry.** No hypothesis is on the eight
terms, apart from the baseline `β`, which does not depend on the strings and on the marked steps.
That the terms are regular is proved, and this uses that differences are taken: the marked steps of
the eight terms are the last two steps of the paths, far from the mark `p`. The constant `C` does
not depend on the mesh, the torus or the diagram. -/
theorem stencil_le_of_geometry {lam c₀ A : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (J : ℕ) : ∃ δ > 0, ∀ K : ℝ, ∃ C : ℝ, ∀ (M n r : ℕ) [NeZero M] (D : Diagram M)
      (v : Tile M) (l m : List ℤ) (a : Fin 2 → ℤ) (b : ℤ) (f g : Flag M)
      (Ext : Comb M → ℝ → Comb M → Comb M → Prop) (P Q : ℝ) (G : ℝ → ℝ) (β : Diagram M → ℝ)
      (B : ℝ), 2 ≤ n → Geometry lam J r D v l m a b f g →
      (∀ p ∈ D.stencilTerms lam v l m a b, β p.2 = β D) →
      Inputs lam c₀ A δ K J n r D (D.stencilTerms lam v l m a b) Ext P Q G β B →
      ‖D.stencil lam v l m a b‖ ≤
        C * (n : ℝ) ^ (-2 - c₀ / 4) * B * ‖(empty M).value lam‖ := by
  obtain ⟨δ, hδ, h⟩ := stencil_le h₀ h₁ hc₀ hA J
  refine ⟨δ, hδ, fun K ↦ ?_⟩
  obtain ⟨C, h⟩ := h K
  refine ⟨C, fun M n r _ D v l m a b f g Ext P Q G β B hn hg hβ hi ↦
    h M n r D v l m a b Ext P Q G β B hn ?_ hi⟩
  exact ready_of_leaves h₀ (by linarith [pi_pos]) hg.regular hg.source hg.banks hg.drop_left
    hg.drop_right hg.left hg.right hg.apart hg.marks hg.marks_s hg.marks_t hg.points
    hg.charge_pos hβ

end Diagram
end StatMech.Tiles
