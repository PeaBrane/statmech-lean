module

public import StatMech.FK.Tiles.TipWalk

/-!
# Restricting an escaping walk to the annulus at a slit tip

Each visit to the inner box resets the starting point of the crossing.
The occupied edges retain their corner sectors on both banks of the slit.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover

/-- Adding occupied bonds preserves crossings of the slit annulus. -/
theorem crosses_mono (r : ℕ) (b : ZMod 2) : Monotone (crosses r b) :=
  fun _ _ h ⟨x, y, hx, hy, hxy⟩ ↦ ⟨x, y, hx, hy, (net r b).linked_mono _ h hxy⟩

variable {M r : ℕ} {b : ZMod 2} {f : Flag M} {A : Finset (Tile M)} {p q : Corner}

private theorem Travel.bounds (h : Travel r b f A p q) (hp : Primal b p.1) :
    Primal b q.1 ∧ (q.2 = true → Split q.1) ∧ radius q.1 ≤ radius p.1 + 1 := by
  obtain ⟨t, _, _, ends⟩ := h
  have step : |p.1.1 - q.1.1| = 1 ∧ |p.1.2 - q.1.2| = 1 := by
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hpr : Primal b t <;>
      simp only [west, east, side, BankChart.west, BankChart.east, hpr, ite_true, ite_false,
        abs_eq_max_neg] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Primal at hp ⊢
    simp only [abs_eq_max_neg] at step
    omega
  · rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [west, east, side, decide_eq_true_eq] <;> exact And.left
  · simp only [radius, abs_eq_max_neg] at step ⊢
    omega

private theorem Travel.linked (h : Travel r b f A p q) (hp : p ∈ band r b) (hq : q ∈ band r b) :
    (net r b).Linked (univ.filter fun e ↦ place f e.val ∈ A) ⟨p, hp⟩ ⟨q, hq⟩ := by
  obtain ⟨t, _, ht, ends⟩ := h
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let e : Bond r b := ⟨t, hp, hq⟩
    exact (net r b).edge_linked _ (e := e) (mem_filter.mpr ⟨mem_univ _, ht⟩)
  · let e : Bond r b := ⟨t, hq, hp⟩
    exact Eq.symm ((net r b).edge_linked _ (e := e) (mem_filter.mpr ⟨mem_univ _, ht⟩))

/-- An escape contains a crossing from radius `r + 2` to `2 * r - 2` by occupied bonds
in the induced annulus, without any boundary identifications. -/
theorem Escape.crosses (h : Escape r b f A) (hr : 8 ≤ r) :
    TipChart.crosses r b (univ.filter fun e : Bond r b ↦ place f e.val ∈ A) := by
  obtain ⟨p, q, hp, hin, hout, path⟩ := h
  let B : Finset (Bond r b) := univ.filter fun e ↦ place f e.val ∈ A
  change TipChart.crosses r b B
  by_contra hno
  let reached (v : Corner) := ∃ hv : v ∈ band r b, ∃ x : ↥(band r b),
    radius x.val.1 = r + 2 ∧ (net r b).Linked B x ⟨v, hv⟩
  suffices Primal b q.1 ∧ radius q.1 < 2 * (r : ℤ) - 2 ∧ (radius q.1 ≤ r + 1 ∨ reached q) by
    omega
  clear hout
  induction path with
  | refl => exact ⟨hp.1, by omega, .inl hin⟩
  | @tail u v _ huv ih =>
    obtain ⟨hu, hlt, hprev⟩ := ih
    obtain ⟨hv, hside, hstep⟩ := huv.bounds hu
    by_cases hsmall : radius v.1 ≤ r + 1
    · exact ⟨hv, by omega, .inl hsmall⟩
    have hband : v ∈ band r b := mem_band.mpr ⟨⟨hv, hside, by omega⟩, by omega⟩
    have link : ∃ x : ↥(band r b), radius x.val.1 = r + 2 ∧ (net r b).Linked B x ⟨v, hband⟩ := by
      rcases hprev with hinner | ⟨hub, x, hx, hxu⟩
      · exact ⟨⟨v, hband⟩, by change radius v.1 = r + 2; omega, rfl⟩
      · exact ⟨x, hx, Eq.trans hxu (huv.linked hub hband)⟩
    refine ⟨hv, ?_, .inr ⟨hband, link⟩⟩
    obtain ⟨x, hx, hxv⟩ := link
    by_contra houter
    exact hno ⟨x, ⟨v, hband⟩, hx, by change radius v.1 = 2 * r - 2; omega, hxv⟩

end StatMech.Tiles.TipChart
