module

public import StatMech.FK.Tiles.Collars
public import StatMech.FK.Tiles.NearCut

/-!
# Neighborhoods for individual factors

At a mark the two banks use different half-boxes. At a point we use a full box. Each
has a margin around the corresponding small strands, relative to the wall when present.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M]

/-- Half-box at the mark after f, on the side of the tile of f. -/
def bankBox (r : ℕ) (f : Flag M) : Finset (Tile M) :=
  univ.filter fun t ↦ ∃ x y : ℤ, |x| ≤ 2 * r ∧ 0 ≤ y ∧ y < 2 * r ∧ t = place f (x, y)

/-- A box with a one-radius margin around the support of the point observable. -/
def pointBox (r : ℕ) (v : Tile M) : Finset (Tile M) :=
  univ.filter fun t ↦ Near (2 * r - 1) v t

/-- The individual regions used for the collar bounds. -/
def siteBox (r : ℕ) : Flag M ⊕ Tile M → Finset (Tile M)
  | .inl f => bankBox r f
  | .inr v => pointBox r v

variable {r : ℕ} {D : Diagram M} {f : Flag M} {t v : Tile M}

theorem near_of_bankBox (h : t ∈ bankBox r f) : Near (2 * r) f.1 t := by
  obtain ⟨x, y, hx, hy, hr, rfl⟩ := (mem_filter.mp h).2
  have he : place f (0, 0) = f.1 := congrArg Prod.fst (lift_zero f)
  rw [← he]
  exact near_place (by simpa using hx) (by simpa [abs_of_nonneg hy] using hr.le)

theorem near_of_pointBox (h : t ∈ pointBox r v) : Near (2 * r - 1) v t :=
  (mem_filter.mp h).2

omit [NeZero M] in
theorem near_add {s : ℕ} {x y z : Tile M} (h : Near r x y) (h' : Near s y z) :
    Near (r + s) x z := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨c, d, hc, hd, rfl⟩ := h'
  exact ⟨a + c, b + d, (abs_add_le ..).trans (by omega), (abs_add_le ..).trans (by omega),
    by simp [move, add_assoc]⟩

end StatMech.Tiles.Diagram
