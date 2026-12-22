module

public import StatMech.Potts.Cubic.Torus

/-!
# Reflections of the periodic cube through opposite bonds

The reflection sends coordinate `i` to `2 a + 1 - x i`, so it exchanges the endpoints of the
bond from `a` to `a + 1` in direction `i`. The offset `a - x i` tells the two halves apart.
`Mirror` lists the only properties of a reflection that the domination argument uses.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Domination

variable {d N : ℕ}

/-- The upper endpoint of an edge of the periodic cube. -/
abbrev tail (e : Fin d × Torus d N) : Torus d N := e.2 + shift N e.1

/-- A bond reflection exchanges the halves and pairs the endpoints of every crossing edge. -/
structure Mirror (d N : ℕ) where
  left : Torus d N → Bool
  flip : Torus d N → Torus d N
  invol : Function.Involutive flip
  swap : ∀ x, left (flip x) = !left x
  edgePerm : Equiv.Perm (Fin d × Torus d N)
  ends : ∀ e, ((edgePerm e).2 = flip e.2 ∧ tail (edgePerm e) = flip (tail e)) ∨
    (tail (edgePerm e) = flip e.2 ∧ (edgePerm e).2 = flip (tail e))
  cross : ∀ e, left e.2 ≠ left (tail e) → tail e = flip e.2

namespace Bond

private def side (c : ZMod N) : Bool := decide (c.val < N / 2)

private theorem val_rev [NeZero N] (c : ZMod N) : (-1 - c).val = N - 1 - c.val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hc := ZMod.val_lt c
  rw [ZMod.val_sub (by rw [ZMod.val_neg_one]; omega), ZMod.val_neg_one]
  rfl

private theorem side_rev [NeZero N] (h : Even N) (c : ZMod N) : side (-1 - c) = !side c := by
  obtain ⟨k, hk⟩ := h
  have hc := ZMod.val_lt c
  rw [Bool.eq_not_iff]
  intro he
  rw [Bool.eq_iff_iff] at he
  simp only [side, decide_eq_true_eq, val_rev] at he
  omega

private theorem cross_rev [NeZero N] (h : Even N) (c : ZMod N) (hc : side c ≠ side (c - 1)) :
    c - 1 = -1 - c := by
  obtain ⟨k, hk⟩ := h
  by_cases h0 : c = 0
  · simp [h0]
  have hv : c.val ≠ 0 := (ZMod.val_ne_zero c).mpr h0
  have hN : 1 < N := by have := ZMod.val_lt c; omega
  have : Fact (1 < N) := ⟨hN⟩
  have h1 : (c - 1).val = c.val - 1 := by
    rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
  apply ZMod.val_injective
  rw [h1, val_rev]
  by_contra hn
  apply hc
  rw [Bool.eq_iff_iff]
  simp only [side, decide_eq_true_eq, h1]
  omega

variable (i : Fin d) (a : ZMod N)

private def left (x : Torus d N) : Bool := side (a - x i)

private def mirror (x : Torus d N) : Torus d N := Function.update x i (2 * a + 1 - x i)

private theorem mirror_self (x : Torus d N) : mirror i a x i = 2 * a + 1 - x i := by
  simp [mirror]

private theorem mirror_ne {j : Fin d} (h : j ≠ i) (x : Torus d N) : mirror i a x j = x j := by
  simp [mirror, h]

private theorem shift_self : shift N i i = 1 := by simp [shift]

private theorem shift_ne {i j : Fin d} (h : j ≠ i) : shift N i j = 0 := by simp [shift, h]

private theorem invol : Function.Involutive (mirror i a) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j; simp [mirror_self]
  · simp [mirror_ne i a h]

private theorem swap [NeZero N] (h : Even N) (x : Torus d N) :
    left i a (mirror i a x) = !left i a x := by
  rw [left, left, mirror_self, ← side_rev h]
  congr 1
  ring

private theorem cross [NeZero N] (h : Even N) (j : Fin d) (x : Torus d N)
    (hx : left i a x ≠ left i a (x + shift N j)) : x + shift N j = mirror i a x := by
  by_cases hij : i = j
  · subst j
    simp only [left, Pi.add_apply, shift_self, sub_add_eq_sub_sub] at hx
    have he := cross_rev h (a - x i) hx
    funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.add_apply, shift_self, mirror_self]
      linear_combination -he
    · simp [mirror_ne i a hj, shift_ne hj]
  · exact absurd (by simp [left, shift_ne hij]) hx

private theorem reverse (x : Torus d N) :
    mirror i a (x + shift N i) + shift N i = mirror i a x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Pi.add_apply, mirror_self, shift_self]
    ring
  · simp [mirror_ne i a h, shift_ne h]

private theorem parallel (j : Fin d) (h : j ≠ i) (x : Torus d N) :
    mirror i a x + shift N j = mirror i a (x + shift N j) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [mirror_self, shift_ne h.symm]
  · simp [mirror_ne i a hk]

private def edge (e : Fin d × Torus d N) : Fin d × Torus d N :=
  (e.1, mirror i a (if e.1 = i then tail e else e.2))

private theorem edge_invol : Function.Involutive (edge i a) := by
  rintro ⟨j, x⟩
  by_cases h : j = i
  · subst j
    simp [edge, tail, reverse, invol i a x]
  · simp [edge, h, invol i a x]

private def reflect [NeZero N] (h : Even N) : Mirror d N where
  left := left i a
  flip := mirror i a
  invol := invol i a
  swap := swap i a h
  edgePerm := Function.Involutive.toPerm _ (edge_invol i a)
  ends := by
    rintro ⟨j, x⟩
    by_cases hj : j = i
    · subst j
      right
      simp [edge, tail, reverse]
    · left
      simp [edge, tail, hj, parallel i a j hj]
  cross e := cross i a h e.1 e.2

private theorem left_ends [NeZero N] (h : Even N) (x : Torus d N) :
    left i (x i) x = true ∧ left i (x i) (x + shift N i) = false := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [left, side, Pi.add_apply, shift_self, sub_add_eq_sub_sub, sub_self, zero_sub,
    ZMod.val_neg_one, ZMod.val_zero, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end Bond

/-- On an even periodic cube some bond reflection separates the endpoints of a given edge. -/
theorem exists_mirror [NeZero N] (h : Even N) (e : Fin d × Torus d N) :
    ∃ M : Mirror d N, M.left e.2 = true ∧ M.left (tail e) = false :=
  ⟨Bond.reflect e.1 (e.2 e.1) h, Bond.left_ends e.1 h e.2⟩

end StatMech.Cubic.Domination
