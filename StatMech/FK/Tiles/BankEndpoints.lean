module

public import StatMech.FK.Tiles.BankChart

/-!
# Physical endpoints of a checker edge at a bank

Rotating a tile preserves the unordered pair of ports. To identify each port with
its corner representative we only cross east and north sides, even on the floor.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.BankChart
open Diagram DiamondCover Classical

variable {M r : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {f : Flag M}

/-- The physical bond has these two ports in any rotation of the tile frame. -/
theorem frame_ends (hD : D.Regular r) (hc : D.Caps cap) (σ : Tile M → Bool)
    (f : Flag M) (t : ℤ × ℤ) :
    Ends (D.network cap σ) (place f t)
      (D.port cap σ (lift f t 2)) (D.port cap σ (lift f t 0)) := by
  have sides : ∀ (s : Bool) (j : Fin 4),
      ((2 + j + 1 = 0 ∨ 2 + j + 1 = partner s 0) ∧
        (0 + j + 1 = 2 ∨ 0 + j + 1 = partner s 2)) ∨
      ((0 + j + 1 = 0 ∨ 0 + j + 1 = partner s 0) ∧
        (2 + j + 1 = 2 ∨ 2 + j + 1 = partner s 2)) := by decide
  have same (i k : Fin 4) (h : k = i ∨ k = partner (σ (place f t)) i) :
      D.port cap σ (place f t, i) = D.port cap σ (place f t, k) := by
    rcases h with rfl | rfl
    · rfl
    · exact port_pass hD.wall_opp hc σ (place f t, i)
  rcases sides (σ (place f t)) f.2 with ⟨h, k⟩ | ⟨h, k⟩
  · exact .inl ⟨same _ _ h, same _ _ k⟩
  · exact .inr ⟨same _ _ h, same _ _ k⟩

private theorem cross_free (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (t : ℤ × ℤ) (hx : |t.1| ≤ 2 * r) (hy : 0 ≤ t.2) (ht : t.2 < 2 * r)
    (a : Fin 4) (ha : a ≠ 3) :
    D.port cap (checker hD.even 0) (lift f t a) =
      D.port cap (checker hD.even 0) (lift f (t + dir a) (a + 2)) := by
  rw [← opp_lift]
  have hw := Bool.eq_false_iff.mpr fun h ↦ ha ((pan t hx hy ht.le a).mp h).2
  exact port_eq hD.wall_opp hc (.inl (.inr ⟨hw, rfl⟩))

/-- The checker turn at the left edge selects the adjacent horizontal flag. -/
theorem west_turn (hD : D.Regular r) (hc : D.Caps cap) (col : Colours hD.even f)
    (t : ℤ × ℤ) :
    D.port cap (checker hD.even 0) (lift f t 2) =
      D.port cap (checker hD.even 0) (lift f t (if Primal (parity hD.even f) t then 3 else 1)) := by
  have side : ∀ (c : ZMod 2) (j : Fin 4),
      partner (decide (c ≠ 0)) (2 + j + 1) =
        (if c + ((0 + j + 1 : Fin 4).val : ZMod 2) = 0 then 3 else 1) + j + 1 := by decide
  rw [port_pass hD.wall_opp hc _ (lift f t 2)]
  simp only [col t, pass, checker, colour, lift, Fin.val_zero, Nat.cast_zero, add_zero, side]

private theorem west_port (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (col : Colours hD.even f) (t : ℤ × ℤ) (hx : |t.1| ≤ 2 * r)
    (hy : 0 ≤ t.2) (ht : t.2 < 2 * r) :
    D.port cap (checker hD.even 0) (lift f t 2) =
      vertex D cap hD.even f (west (parity hD.even f) t) := by
  by_cases hp : Primal (parity hD.even f) t
  · rw [west, ite_eq_left hp]
    rfl
  have hu : Primal (parity hD.even f) (t.1, t.2 + 1) := by
    have := ZMod.val_lt (parity hD.even f)
    simp only [Primal] at hp ⊢
    omega
  have up := cross_free hD hc pan t hx hy ht 1 (by decide)
  rw [show t + dir 1 = (t.1, t.2 + 1) by ext <;> simp [dir]] at up
  rw [west, ite_eq_right hp, vertex, west_turn hD hc col, ite_eq_right hp, up,
    west_turn hD hc col (t.1, t.2 + 1), ite_eq_left hu]
  rfl

/-- On every tile of the bank strip the capped checker network uses the two
selected diagonal corners, including tiles whose bottom side is a wall. -/
theorem mark_ends (hD : D.Regular r) (hc : D.Caps cap) (pan : Panel D f r)
    (col : Colours hD.even f) (t : ℤ × ℤ) (ht : Strip r t) :
    Ends (D.network cap (checker hD.even 0)) (place f t)
      (vertex D cap hD.even f (west (parity hD.even f) t))
      (vertex D cap hD.even f (east (parity hD.even f) t)) := by
  obtain ⟨hl, hr, hy, ht⟩ := ht
  have hx : |t.1| ≤ 2 * r := abs_le.mpr ⟨hl, hr.le⟩
  have hx' : |t.1 + 1| ≤ 2 * r := by rw [abs_le]; omega
  have next := cross_free hD hc pan t hx hy ht 0 (by decide)
  rw [show t + dir 0 = (t.1 + 1, t.2) by ext <;> simp [dir], zero_add] at next
  have corner : east (parity hD.even f) t = west (parity hD.even f) (t.1 + 1, t.2) := by
    have := ZMod.val_lt (parity hD.even f)
    unfold east west
    split_ifs <;> first | rfl | simp only [Primal] at *; omega
  rw [corner, ← west_port hD hc pan col t hx hy ht,
    ← west_port hD hc pan col (t.1 + 1, t.2) hx' hy ht, ← next]
  exact frame_ends hD hc _ f t

end StatMech.Tiles.BankChart
