module

public import StatMech.Percolation.Encounter
import Mathlib.Data.Set.Countable

/-! Finite connected sets suffice as boxes for the two exterior tests.
A countable connected graph admits a countable family covering every triple. -/
@[expose] public section
noncomputable section
open SimpleGraph Finset
namespace StatMech.CMR.BK

variable {V : Type*} {H : SimpleGraph V} {x y : V} {B D : Finset V}

theorem ConnectedInside.union [DecidableEq V] (hB : ConnectedInside H B)
    (hD : ConnectedInside H D) (hx : x ∈ B) (hx' : x ∈ D) : ConnectedInside H (B ∪ D) := by
  intro u hu v hv C hC
  have h (t : V) (ht : t ∈ B ∪ D) : (exterior H C).Reachable x t := by
    rcases mem_union.mp ht with ht | ht
    · exact hB x hx t ht C (Disjoint.mono_left subset_union_left hC)
    · exact hD x hx' t ht C (Disjoint.mono_left subset_union_right hC)
  exact (h u hu).symm.trans (h v hv)

theorem exists_connected_pair (h : H.Reachable x y) :
    ∃ B : Finset V, ConnectedInside H B ∧ x ∈ B ∧ y ∈ B := by
  classical
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    refine ⟨{x}, ?_, mem_singleton_self x, mem_singleton_self x⟩
    intro u hu v hv C _
    rw [mem_singleton.mp hu, mem_singleton.mp hv]
  | @tail u v _ huv ih =>
    obtain ⟨B, hb, hx, hu⟩ := ih
    refine ⟨insert v B, ?_, mem_insert_of_mem hx, mem_insert_self _ _⟩
    intro a ha b hb' C hd
    have hr (t : V) (ht : t ∈ insert v B) : (exterior H C).Reachable u t := by
      rcases mem_insert.mp ht with rfl | ht
      · exact Adj.reachable ⟨huv, disjoint_left.mp hd (mem_insert_of_mem hu),
          disjoint_left.mp hd (mem_insert_self _ _)⟩
      · exact hb u hu t ht C (Disjoint.mono_left (subset_insert _ _) hd)
    exact (hr a ha).symm.trans (hr b hb')

theorem exists_connected_boxes [Countable V] (h : H.Preconnected) :
    ∃ boxes : ℕ → Finset V, (∀ n, ConnectedInside H (boxes n)) ∧
      ∀ x y z, ∃ n, x ∈ boxes n ∧ y ∈ boxes n ∧ z ∈ boxes n := by
  classical
  let S := {B | ConnectedInside H B}
  have hs : S.Nonempty := ⟨∅, fun _ hx => False.elim (notMem_empty _ hx)⟩
  obtain ⟨boxes, hb⟩ := (Set.to_countable S).exists_eq_range hs
  refine ⟨boxes, fun n => show boxes n ∈ S from hb ▸ Set.mem_range_self n, ?_⟩
  intro x y z
  obtain ⟨B, hB, hx, hy⟩ := exists_connected_pair (h x y)
  obtain ⟨D, hD, hx', hz⟩ := exists_connected_pair (h x z)
  have hmem : B ∪ D ∈ S := hB.union hD hx hx'
  rw [hb] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, hn ▸ mem_union_left _ hx, hn ▸ mem_union_left _ hy, hn ▸ mem_union_right _ hz⟩

end StatMech.CMR.BK
