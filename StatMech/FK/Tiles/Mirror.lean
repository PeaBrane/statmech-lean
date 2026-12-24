module

public import StatMech.FK.Tiles.Weights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Mirror images of tile diagrams

The reflection in an axis cut of the torus exchanges the two halves. A side on the cut is its own
mirror image, seen from the other tile.

* `half_mirrorTile`, `mirror_eq_opp`: the two facts above.
* `drop_reflect`: in a mirror image the drop at a mark changes its sign. So the odd copies in
  [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534) are walls with negated drops.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

/-! ### The mirror image of a flag -/

/-- The mirror image of a tile. -/
def mirrorTile (axis : Bool) (k : ZMod M) (t : Tile M) : Tile M :=
  if axis then (t.1, 2 * k - 1 - t.2) else (2 * k - 1 - t.1, t.2)

theorem mirror_eq (axis : Bool) (k : ZMod M) (f : Flag M) :
    mirror axis k f = (mirrorTile axis k f.1, flipDir axis f.2) := by
  cases axis <;> rfl

theorem flipDir_flipDir (axis : Bool) (d : Fin 4) : flipDir axis (flipDir axis d) = d := by
  cases axis <;> fin_cases d <;> rfl

theorem mirrorTile_mirrorTile (axis : Bool) (k : ZMod M) (t : Tile M) :
    mirrorTile axis k (mirrorTile axis k t) = t := by
  cases axis <;> simp [mirrorTile]

theorem mirror_mirror (axis : Bool) (k : ZMod M) (f : Flag M) :
    mirror axis k (mirror axis k f) = f := by
  simp only [mirror_eq, flipDir_flipDir, mirrorTile_mirrorTile]

theorem mirror_opp (axis : Bool) (k : ZMod M) (f : Flag M) :
    mirror axis k (opp f) = opp (mirror axis k f) := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases axis <;> fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [mirror, opp, move, dir] <;> ring

variable [NeZero M]

private theorem val_neg_one_sub (z : ZMod M) : (-1 - z).val = M - 1 - z.val := by
  have hz := ZMod.val_lt z
  obtain ⟨n, hn⟩ : ∃ n, n + z.val + 1 = M := ⟨M - 1 - z.val, by omega⟩
  have h : (n : ZMod M) + z + 1 = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod M) hn
    simpa using this
  have h' : -1 - z = n := by linear_combination -h
  rw [h', ZMod.val_natCast_of_lt (by omega)]
  omega

theorem half_mirrorTile (heven : Even M) (axis : Bool) (k : ZMod M) (t : Tile M) :
    Half axis k (mirrorTile axis k t) ↔ ¬Half axis k t := by
  have h (a : ZMod M) : (2 * k - 1 - a - k).val = M - 1 - (a - k).val := by
    rw [← val_neg_one_sub]
    congr 1
    ring
  obtain ⟨n, hn⟩ := heven
  have hx := ZMod.val_lt (t.1 - k)
  have hy := ZMod.val_lt (t.2 - k)
  cases axis
  · change (2 * k - 1 - t.1 - k).val < M / 2 ↔ ¬(t.1 - k).val < M / 2
    rw [h]
    omega
  · change (2 * k - 1 - t.2 - k).val < M / 2 ↔ ¬(t.2 - k).val < M / 2
    rw [h]
    omega

private theorem next_eq (heven : Even M) {a k : ZMod M} (h : (a - k).val < M / 2)
    (h' : ¬(a + 1 - k).val < M / 2) : 2 * k - 1 - a = a + 1 := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨n, hn, hz⟩ : ∃ n < M / 2, a - k = (n : ZMod M) :=
    ⟨(a - k).val, h, (ZMod.natCast_zmod_val _).symm⟩
  have h1 : a + 1 - k = ((n + 1 : ℕ) : ZMod M) := by
    push_cast
    linear_combination hz
  rw [h1, ZMod.val_natCast_of_lt (by omega)] at h'
  have h2 : ((n + n + 2 : ℕ) : ZMod M) = 0 := by
    rw [show n + n + 2 = M by omega, ZMod.natCast_self]
  push_cast at h2
  linear_combination -2 * hz - h2

private theorem prev_eq {a k : ZMod M} (h : (a - k).val < M / 2)
    (h' : ¬(a - 1 - k).val < M / 2) : 2 * k - 1 - a = a - 1 := by
  obtain ⟨n, hn, hz⟩ : ∃ n < M / 2, a - k = (n : ZMod M) :=
    ⟨(a - k).val, h, (ZMod.natCast_zmod_val _).symm⟩
  obtain rfl | hn0 := Nat.eq_zero_or_pos n
  · push_cast at hz
    linear_combination -2 * hz
  have h1 : a - 1 - k = ((n - 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_pred hn0]
    linear_combination hz
  rw [h1, ZMod.val_natCast_of_lt (by omega)] at h'
  omega

/-- A side on the cut is its own mirror image, seen from the other tile. -/
theorem mirror_eq_opp (heven : Even M) {axis : Bool} {k : ZMod M} {f : Flag M}
    (h : Half axis k f.1) (h' : ¬Half axis k (opp f).1) : mirror axis k f = opp f := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases axis <;> simp only [Half, Bool.false_eq_true, ite_true, ite_false] at h h' <;>
    fin_cases d <;> simp only [opp, move, dir] at h' <;> simp at h h'
  all_goals first
    | exact absurd h (not_lt.2 h')
    | (refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [mirror, opp, move, dir]
       first
        | exact next_eq heven h (not_lt.2 h')
        | (rw [← sub_eq_add_neg]
           exact prev_eq h (not_lt.2 (by rwa [sub_eq_add_neg _ (1 : ZMod M)]))))

theorem onCut_mirror (heven : Even M) {axis : Bool} {k : ZMod M} {f : Flag M} :
    OnCut axis k (mirror axis k f) ↔ OnCut axis k f := by
  have h1 : Half axis k (mirror axis k f).1 ↔ ¬Half axis k f.1 := by
    rw [mirror_eq]
    exact half_mirrorTile heven ..
  have h2 : Half axis k (opp (mirror axis k f)).1 ↔ ¬Half axis k (opp f).1 := by
    rw [← mirror_opp, mirror_eq]
    exact half_mirrorTile heven ..
  rw [OnCut, OnCut, h1, h2]
  tauto

variable (lam : ℝ) (r : ℕ) (D : Diagram M)

omit [NeZero M] in
/-- In a reflected copy the drop at a mark changes its sign. -/
theorem drop_reflect (hD : ∀ f, D.string (opp f) = -D.string f) (axis : Bool) (k : ZMod M)
    (f : Flag M) :
    (D.reflect axis k).drop lam (mirror axis k (along f 1)) = -D.drop lam f := by
  have h1 : mirror axis k (along (mirror axis k (along f 1)) 1) = f := by
    obtain ⟨⟨x, y⟩, d⟩ := f
    cases axis <;> fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [mirror, along, move, dir] <;> ring
  have h2 : mirror axis k (stem (mirror axis k (along f 1))) = opp (stem f) := by
    obtain ⟨⟨x, y⟩, d⟩ := f
    cases axis <;> fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [mirror, stem, along, opp, move, dir] <;> ring
  simp only [drop, reflect, mirror_mirror, h1, h2, hD]
  ring

omit [NeZero M] in
theorem reflect_reflect (axis : Bool) (k : ZMod M) :
    (D.reflect axis k).reflect axis k = D := by
  obtain ⟨w, b, h, s, o⟩ := D
  simp only [reflect, mirror_mirror, Option.map_map]
  congr 1
  funext f
  cases o f <;> simp

end Diagram
end StatMech.Tiles
