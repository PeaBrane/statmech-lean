module

public import StatMech.CMR.Coalescence.Label
public import StatMech.Percolation.Encounter

/-! The local filling event on a labelled subgraph of a locally finite graph.
On this event every infinite exterior arm of the prescribed colour meeting
the boundary joins the same connected box. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR
open BK

variable {V : Type*} {H G : SimpleGraph V} {B : Finset V} {s : Bool} {q : V → Bool}

/-- The overlap equals `s` inside the box. Every edge of the ambient graph
from the box is blue precisely when its other endpoint also has overlap `s`. -/
def FilledAt (H : SimpleGraph V) (B : Finset V) (s : Bool) (q : V → Bool)
    (G : SimpleGraph V) : Prop :=
  (∀ x ∈ B, q x = s) ∧ ∀ x ∈ B, ∀ y, H.Adj x y → (G.Adj x y ↔ q y = s)

variable [H.LocallyFinite]

/-- Deleting the finite outer boundary forces the ambient connecting path to
remain inside the box. Filling makes each of its edges a blue edge of colour `s`. -/
theorem FilledAt.connectedInside (hf : FilledAt H B s q G) (hB : ConnectedInside H B) :
    ConnectedInside (colourGraph G q s) B := by
  classical
  let D := (boundary_finite H B).toFinset
  have hD (y : V) : y ∈ D ↔ Boundary H B y := Set.Finite.mem_toFinset _
  have hd : Disjoint B D :=
    Finset.disjoint_left.mpr fun y hy hyD => ((hD y).mp hyD).1 hy
  intro x hx y hy C hC
  have hxy := hB x hx y hy D hd
  rw [reachable_iff_reflTransGen] at hxy
  suffices h : y ∈ B ∧ (exterior (colourGraph G q s) C).Reachable x y from h.2
  clear hy
  induction hxy with
  | refl => exact ⟨hx, .rfl⟩
  | @tail u v _ huv ih =>
    have hv : v ∈ B := by
      by_contra hn
      exact huv.2.2 ((hD v).mpr ⟨hn, u, ih.1, huv.1⟩)
    have he : (colourGraph G q s).Adj u v :=
      ⟨(hf.2 u ih.1 v huv.1).mpr (hf.1 v hv), hf.1 u ih.1, hf.1 v hv⟩
    exact ⟨hv, ih.2.trans (Adj.reachable ⟨he, Finset.disjoint_left.mp hC ih.1,
      Finset.disjoint_left.mp hC hv⟩)⟩

theorem FilledAt.coalesces (hf : FilledAt H B s q G) (hB : ConnectedInside H B) :
    Coalesces H (colourGraph G q s) B := by
  have enter (x : V) (hx : Arm H (colourGraph G q s) B x) :
      ∃ u ∈ B, (colourGraph G q s).Adj u x := by
    have hs : q x = s := by
      by_contra hn
      apply hx.2
      refine (Set.finite_singleton x).subset fun y hy => ?_
      by_contra hne
      obtain ⟨_, h⟩ := Reachable.nonempty_neighborSet_left (Ne.symm (show y ≠ x from hne)) hy
      exact hn h.1.2.1
    obtain ⟨u, hu, hux⟩ := hx.1.2
    exact ⟨u, hu, (hf.2 u hu x hux).mpr hs, hf.1 u hu, hs⟩
  intro x y hx hy
  obtain ⟨u, hu, hux⟩ := enter x hx
  obtain ⟨v, hv, hvy⟩ := enter y hy
  have huv := hf.connectedInside hB u hu v hv ∅ (by simp)
  exact hux.symm.reachable.trans ((huv.mono (exterior_le _ _)).trans hvy.reachable)

end StatMech.CMR
