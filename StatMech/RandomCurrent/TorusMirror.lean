module

public import StatMech.RandomCurrent.TorusMirrorBase
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Reflections through opposite bonds of an even torus

The cyclic offset of a site is counted backwards from the chosen bond. The two halves
then correspond to the two halves of `Fin N`, and reflection reverses the offset.
-/
@[expose] public section
noncomputable section
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N]

namespace Bond

private def side (x : Fin N) : Bool := decide (x.val < N / 2)

omit [NeZero N] in
private theorem side_rev (h : Even N) (x : Fin N) : side x.rev = !side x := by
  obtain ⟨k, hk⟩ := h
  rw [Bool.eq_not_iff]
  intro he
  rw [Bool.eq_iff_iff] at he
  simp only [side, decide_eq_true_eq, Fin.val_rev] at he
  omega

private theorem cross_rev (h : Even N) (x : Fin N) (hx : side x ≠ side (x - 1)) :
    x - 1 = x.rev := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  apply Fin.ext
  rw [Fin.coe_sub_one, Fin.val_rev]
  split
  · next h0 => simp [h0]
  · next h0 =>
    have hx0 : x.val ≠ 0 := Fin.val_ne_zero_iff.mpr h0
    by_contra hn
    apply hx
    rw [Bool.eq_iff_iff]
    simp only [side, decide_eq_true_eq, Fin.coe_sub_one, ite_eq_right h0]
    omega

variable (i : Fin 3) (a : Fin N)

private def left (x : Vertex N) : Bool := side (a - x i)

private def mirror (x : Vertex N) : Vertex N :=
  Function.update x i (a - (a - x i).rev)

private theorem invol : Function.Involutive (mirror i a) := by
  intro x
  simp [mirror, Function.update_idem]

private theorem swap (h : Even N) (x : Vertex N) :
    left i a (mirror i a x) = !left i a x := by
  simpa [left, mirror] using side_rev h (a - x i)

private theorem cross (h : Even N) (j : Fin 3) (x : Vertex N)
    (hx : left i a x ≠ left i a (nextV j x)) :
    nextV j x = mirror i a x := by
  by_cases hij : i = j
  · subst j
    simp only [left, nextV, Function.update_self, sub_add_eq_sub_sub] at hx
    have he := cross_rev h (a - x i) hx
    rw [nextV, mirror, ← he, ← sub_add_eq_sub_sub, sub_sub_cancel]
  · exact False.elim (hx (by simp [left, nextV, hij]))

private theorem reverse (x : Vertex N) :
    nextV i (mirror i a (nextV i x)) = mirror i a x := by
  simp only [nextV, mirror, Function.update_self, Function.update_idem,
    sub_add_eq_sub_sub, Fin.rev_sub, sub_add_cancel]

private theorem parallel (j : Fin 3) (h : j ≠ i) (x : Vertex N) :
    nextV j (mirror i a x) = mirror i a (nextV j x) := by
  simp only [nextV, mirror, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

private def edge (e : Edge N) : Edge N :=
  (e.1, mirror i a (if e.1 = i then nextV e.1 e.2 else e.2))

private theorem edge_invol : Function.Involutive (edge i a) := by
  rintro ⟨j, x⟩
  by_cases h : j = i
  · subst j
    simp [edge, reverse, invol i a x]
  · simp [edge, h, invol i a x]

private def reflect (h : Even N) : Mirror N where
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
      change nextV i (edge i a (i, x)).2 = mirror i a x ∧
        (edge i a (i, x)).2 = mirror i a (nextV i x)
      simp [edge, reverse]
    · left
      change (edge i a (j, x)).2 = mirror i a x ∧
        nextV j (edge i a (j, x)).2 = mirror i a (nextV j x)
      simp [edge, hj, parallel i a j hj]
  cross := cross i a h

/-- The bond at offset zero crosses into the opposite half. -/
theorem exists_mirror_at (h : Even N) (i : Fin 3) (x : Vertex N) :
    ∃ M : Mirror N, M.left x = true ∧ M.left (nextV i x) = false := by
  refine ⟨reflect i (x i) h, ?_⟩
  change left i (x i) x = true ∧ left i (x i) (nextV i x) = false
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [left, side, nextV, Function.update_self, sub_add_eq_sub_sub, sub_self,
    Fin.coe_sub_one, ite_true, Fin.val_zero, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end Bond

theorem exists_mirror (heven : Even N) (e : Edge N) :
    ∃ M : Mirror N, M.left e.2 = true ∧ M.left (nextV e.1 e.2) = false :=
  Bond.exists_mirror_at heven e.1 e.2

end StatMech.RandomCurrent.Torus
