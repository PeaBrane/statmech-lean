module

public import StatMech.FK.Tiles.DiamondNet

/-!
# Incident bonds in a point annulus

At an interior vertex every ambient tile meeting its reference loop represents a bond
of the induced annulus. The other endpoint need not be interior.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.DiamondCover
open Diagram ThreeState.SquareBox

variable {M r : ℕ} {v : Tile M} {c : ℤ × ℤ}

private theorem lift_side {u b : ZMod M} {x : ℤ}
    (h : b = u + x ∨ b + 1 = u + x) :
    ∃ a : ℤ, a ≤ x ∧ x ≤ a + 1 ∧ u + a = b := by
  rcases h with h | h
  · exact ⟨x, le_rfl, by omega, h.symm⟩
  refine ⟨x - 1, by omega, by omega, ?_⟩
  rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h, add_sub_cancel_right]

private theorem neighbor_of_touches {z t : ℤ × ℤ} (h : Touches t (embed c z)) :
    ∃ w, Adj z w ∧ label (embed c z) (embed c w) = t := by
  -- Reflect the corner across the tile centre, in checker coordinates.
  let a := (embed c z).1 - t.1
  let b := (embed c z).2 - t.2
  refine ⟨(z.1 + 1 - a - b, z.2 + b - a), ?_, ?_⟩
  · simp only [Touches, Adj, a, b, abs_eq_max_neg] at h ⊢
    omega
  apply Prod.ext <;> simp only [Touches, label, a, b, embed] at h ⊢ <;> omega

variable [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}

/-- Every edge incident to an interior chart port comes from a bond of the annulus.
The ambient edge can initially lie anywhere on the torus. -/
theorem chart_inside (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hz : c ∈ centers r (colour hD.even (v, 0))) :
    let f := chartPort D cap hD.even v c (scale r)
    let g := chartBond v c (scale r)
    let G := D.network cap (checker hD.even 0)
    ∀ z, z ∉ boundary (scale r) → ∀ b, G.src b = f z ∨ G.dst b = f z → b ∈ Set.range g := by
  dsimp only
  intro z hzi b hb
  let u : CheckerVertex hD.even := ⟨project v (embed c z.val),
    (primal_iff hD.even).mp (primal_embed (center_spec hz).2 z.val)⟩
  have hu : u.val ∈ pointBox r v :=
    (tile_fits hr hD hz (mem_annulus.mp z.property).2
      (t := embed c z.val) (by simp [Touches]) v).1
  have hi : (checkerNetwork hD.even).src b = u ∨ (checkerNetwork hD.even).dst b = u := by
    have eq := fun g ↦ point_port_eq_iff hD hv hc (f := (u.val, 2)) (g := g) hu
    rcases hb with hb | hb
    · left
      apply (checkerVertexEquiv hD.even).injective
      rw [checkerVertexEquiv_src]
      exact ((eq (b, 0)).mp hb.symm).symm
    right
    apply (checkerVertexEquiv hD.even).injective
    rw [checkerVertexEquiv_dst]
    exact ((eq (b, 2)).mp hb.symm).symm
  obtain ⟨hx, hy⟩ := (checkerNetwork_incident_iff hD.even b u).mp hi
  obtain ⟨x, hx₁, hx₂, ex⟩ := lift_side (u := v.1) (x := (embed c z.val).1) hx
  obtain ⟨y, hy₁, hy₂, ey⟩ := lift_side (u := v.2) (x := (embed c z.val).2) hy
  obtain ⟨w, hw, he⟩ := neighbor_of_touches (c := c) (z := z.val) (t := (x, y))
    ⟨hx₁, hx₂, hy₁, hy₂⟩
  have hw' : w ∈ annulus (scale r) := by
    by_contra ho
    exact hzi ⟨w, hw, ho⟩
  have e : project v (label (embed c z.val) (embed c w)) = b := by
    rw [he]
    exact Prod.ext ex ey
  have hor : Forward z.val w ∨ Forward w z.val := by
    simp only [Adj, Forward, abs_eq_max_neg] at hw ⊢
    omega
  rcases hor with h | h
  · exact ⟨⟨(z, ⟨w, hw'⟩), h⟩, e⟩
  refine ⟨⟨(⟨w, hw'⟩, z), h⟩, ?_⟩
  change project v (label (embed c w) (embed c z.val)) = b
  simpa only [label, min_comm] using e

end StatMech.Tiles.DiamondCover
