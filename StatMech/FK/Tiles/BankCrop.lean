module

public import StatMech.FK.Tiles.BankWalk

/-!
# Restricting an escaping walk to the bank half-annulus

After each exit from the inner box, track the occupied connection from that exit
until the walk returns to the box or reaches the outer rim.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover

variable {M r : ℕ} {b : ZMod 2} {f : Flag M} {A : Finset (Tile M)} {p q : ℤ × ℤ}

private theorem Travel.bounds (h : Travel r b f A p q) (hp : Primal b p) :
    Primal b q ∧ 0 ≤ q.2 ∧ radius q ≤ radius p + 1 := by
  have step : |p.1 - q.1| = 1 ∧ |p.2 - q.2| = 1 ∧ 0 ≤ q.2 := by
    obtain ⟨t, ht, _, ends⟩ := h
    have := ht.2.2.1
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hpr : Primal b t <;>
      simp only [west, east, hpr, ite_true, ite_false, abs_eq_max_neg] <;> omega
  refine ⟨?_, step.2.2, ?_⟩
  · unfold Primal at hp ⊢
    simp only [abs_eq_max_neg] at step
    omega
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

/-- An escaping walk crosses the induced half-annulus using only occupied bonds,
without any identifications on the boundary. -/
theorem Escape.crosses (h : Escape r b f A) (hr : 8 ≤ r) :
    BankChart.crosses r b (univ.filter fun e ↦ place f e.val ∈ A) := by
  obtain ⟨p, q, hp, hin, hout, path⟩ := h
  let B : Finset (Bond r b) := univ.filter fun e ↦ place f e.val ∈ A
  change BankChart.crosses r b B
  by_contra hno
  let reached (v : ℤ × ℤ) := ∃ hv : v ∈ band r b, ∃ x : ↥(band r b),
    radius x.val = r + 1 ∧ (net r b).Linked B x ⟨v, hv⟩
  suffices Primal b q ∧ radius q < 2 * (r : ℤ) - 1 ∧ (radius q ≤ r ∨ reached q) by
    omega
  clear hout
  induction path with
  | refl => exact ⟨hp.1, by omega, .inl hin⟩
  | @tail u v _ huv ih =>
    obtain ⟨hu, hlt, hprev⟩ := ih
    obtain ⟨hv, hfloor, hstep⟩ := huv.bounds hu
    by_cases hsmall : radius v ≤ r
    · exact ⟨hv, by omega, .inl hsmall⟩
    have hband : v ∈ band r b := mem_band.mpr ⟨⟨hv, hfloor, by omega⟩, by omega⟩
    have link : ∃ x : ↥(band r b), radius x.val = r + 1 ∧ (net r b).Linked B x ⟨v, hband⟩ := by
      rcases hprev with hinner | ⟨hub, x, hx, hxu⟩
      · exact ⟨⟨v, hband⟩, by change radius v = r + 1; omega, rfl⟩
      · exact ⟨x, hx, Eq.trans hxu (huv.linked hub hband)⟩
    refine ⟨hv, ?_, .inr ⟨hband, link⟩⟩
    obtain ⟨x, hx, hxv⟩ := link
    by_contra houter
    exact hno ⟨x, ⟨v, hband⟩, hx, by change radius v = 2 * r - 1; omega, hxv⟩

end StatMech.Tiles.BankChart
