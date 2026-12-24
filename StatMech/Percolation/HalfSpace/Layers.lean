module

public import StatMech.Percolation.HalfSpace.Count
import Mathlib.Tactic.Ring

/-!
# Nearest-neighbour steps in `ℤ^k × Y`

Facts about graphs on `ℤ^k × Y` in which an edge is one step in one horizontal direction, or changes
the height only: such a graph is layered, horizontal boxes are connected inside it, and it is
connected and locally finite if the graph of the vertical steps is.
-/

@[expose] public section
noncomputable section
open Finset Function SimpleGraph StatMech.CMR.BK

namespace StatMech.HalfSpace

variable {k : ℕ} {Y : Type*} {H : SimpleGraph ((Fin k → ℤ) × Y)} {R : Y → Y → Prop}

/-- An edge is one step in one horizontal direction, or a vertical step given by the relation
`R`. -/
def Steps (H : SimpleGraph ((Fin k → ℤ) × Y)) (R : Y → Y → Prop) : Prop :=
  ∀ x y, H.Adj x y ↔ (x.2 = y.2 ∧ ∑ i, |x.1 i - y.1 i| = 1) ∨ (x.1 = y.1 ∧ R x.2 y.2)

theorem Steps.layered (hH : Steps H R) : Layered H := by
  intro x y h
  refine ((hH x y).mp h).imp (fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i ↦ ?_⟩) And.left
  exact (single_le_sum (f := fun i ↦ |x.1 i - y.1 i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans
    h₂.le

theorem Steps.finite_neighborSet (hH : Steps H R) (hR : ∀ h, {h' | R h h'}.Finite)
    (x : (Fin k → ℤ) × Y) : (H.neighborSet x).Finite := by
  obtain ⟨r, hr⟩ := Packing.bounded {x.1}
  replace hr := hr x.1 (mem_singleton_self _)
  refine (((box k (-(r + 1)) (r + 2)).finite_toSet.prod (Set.finite_singleton x.2)).union
    ((Set.finite_singleton x.1).prod (hR x.2))).subset fun y hy ↦ ?_
  rcases (hH x y).mp hy with ⟨h, -⟩ | ⟨h, h'⟩
  · refine .inl ⟨mem_coe.mpr (mem_box.mpr fun i ↦ ?_), h.symm⟩
    have h₁ := abs_le.mp (hH.layered.abs_le hy i)
    have h₂ := abs_le.mp (hr i)
    omega
  · exact .inr ⟨h.symm, h'⟩

/-- Inside a box, any two points at the same height are connected by horizontal steps. -/
theorem Steps.reflTransGen_box (hH : Steps H R) {a b : ℤ} {y : Fin k → ℤ} (hy : y ∈ box k a b)
    (h : Y) (N : ℕ) : ∀ x ∈ box k a b, ∑ i, (x i - y i).natAbs = N →
      Relation.ReflTransGen (fun u v ↦ H.Adj u v ∧ u ∈ box k a b ×ˢ {h} ∧ v ∈ box k a b ×ˢ {h})
        (x, h) (y, h) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hx hN
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hxi := mem_box.mp hx i
    have hyi := mem_box.mp hy i
    obtain ⟨s, hs, hlt, hmem⟩ : ∃ s : ℤ, |s| = 1 ∧ (x i + s - y i).natAbs < (x i - y i).natAbs ∧
        a ≤ x i + s ∧ x i + s < b := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact ⟨1, by simp, by omega, by omega⟩
      · exact ⟨-1, by simp, by omega, by omega⟩
    set x' := update x i (x i + s) with hx'
    have hother (j) (hj : j ≠ i) : x' j = x j := update_of_ne hj _ _
    have hself : x' i = x i + s := update_self _ _ _
    have hbox : x' ∈ box k a b := mem_box.mpr fun j ↦ by
      by_cases hj : j = i
      · rw [hj, hself]
        exact hmem
      · rw [hother j hj]
        exact mem_box.mp hx j
    have hadj : H.Adj (x, h) (x', h) := by
      refine (hH _ _).mpr (.inl ⟨rfl, ?_⟩)
      rw [sum_eq_single i (fun j _ hj ↦ by simp [hother j hj]) fun h ↦ absurd (mem_univ i) h]
      change |x i - x' i| = 1
      rw [hself, sub_add_cancel_left, abs_neg, hs]
    refine .head ⟨hadj, mem_product.mpr ⟨hx, mem_singleton_self h⟩,
      mem_product.mpr ⟨hbox, mem_singleton_self h⟩⟩ (ih _ ?_ x' hbox rfl)
    rw [← hN]
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, by rwa [hself]⟩
    by_cases hj : j = i
    · rw [hj, hself]
      exact hlt.le
    · rw [hother j hj]

theorem Steps.connectedInside_layer (hH : Steps H R) (n : ℕ) (h : Y) :
    ConnectedInside H (layer k n h) := by
  rintro ⟨x, h₁⟩ hx ⟨y, h₂⟩ hy C hC
  obtain ⟨hx', rfl⟩ : x ∈ box k 0 n ∧ h = h₁ := by simpa [layer] using hx
  obtain ⟨hy', rfl⟩ : y ∈ box k 0 n ∧ h = h₂ := by simpa [layer] using hy
  refine (reachable_iff_reflTransGen _ _).mpr
    (Relation.ReflTransGen.mono (fun u v huv ↦ ?_) _ _ (hH.reflTransGen_box hy' h _ x hx' rfl))
  exact ⟨huv.1, disjoint_left.mp hC huv.2.1, disjoint_left.mp hC huv.2.2⟩

theorem Steps.preconnected (hH : Steps H R) (hR : ∀ h h', Relation.ReflTransGen R h h') :
    H.Preconnected := by
  rintro ⟨x, h⟩ ⟨y, h'⟩
  have hv : H.Reachable (x, h) (x, h') := by
    have hr := hR h h'
    induction hr with
    | refl => exact .rfl
    | tail _ hs ih => exact ih.trans (Adj.reachable ((hH _ _).mpr (.inr ⟨rfl, hs⟩)))
  obtain ⟨r, hr⟩ := Packing.bounded {x, y}
  have hmem {z : Fin k → ℤ} (hz : ∀ i, |z i| ≤ (r : ℤ)) : z ∈ box k (-r) (r + 1) := by
    refine mem_box.mpr fun i ↦ ?_
    have := abs_le.mp (hz i)
    omega
  refine hv.trans ((reachable_iff_reflTransGen _ _).mpr
    (Relation.ReflTransGen.mono (fun u v huv ↦ huv.1) _ _ (hH.reflTransGen_box
      (hmem (hr y (by simp))) h' _ x (hmem (hr x (by simp))) rfl)))

end StatMech.HalfSpace
