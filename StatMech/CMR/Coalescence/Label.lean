module

public import StatMech.CMR.Coalescence

/-! Passing from single-colour uniqueness to a bound on all infinite clusters. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR.BK

variable {V α : Type*} {G : SimpleGraph V} {q : V → α} {a : α} {x y : V}

def colourGraph (G : SimpleGraph V) (q : V → α) (a : α) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ q x = a ∧ q y = a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Compatible (G : SimpleGraph V) (q : V → α) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → q x = q y

theorem colourGraph_le (G : SimpleGraph V) (q : V → α) (a : α) :
    colourGraph G q a ≤ G := fun _ _ h => h.1

theorem Compatible.reachable (hc : Compatible G q) (h : G.Reachable x y) (hx : q x = a) :
    q y = a ∧ (colourGraph G q a).Reachable x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨hx, .rfl⟩
  | tail _ huv ih =>
    have hv := (hc huv).symm.trans ih.1
    exact ⟨hv, ih.2.trans (Adj.reachable ⟨huv, ih.1, hv⟩)⟩

theorem Compatible.infiniteAt (hc : Compatible G q) (hi : InfiniteAt G x) (hx : q x = a) :
    InfiniteAt (colourGraph G q a) x :=
  Set.Infinite.mono (fun _ h => (hc.reachable h hx).2) hi

theorem Compatible.unique (hc : Compatible G q)
    (hu : ∀ a, AtMostOne (colourGraph G q a)) (hx : InfiniteAt G x)
    (hy : InfiniteAt G y) (he : q x = q y) : G.Reachable x y :=
  (hu _ x y (hc.infiniteAt hx he) (hc.infiniteAt hy rfl)).mono (colourGraph_le _ _ _)

end StatMech.CMR.BK
