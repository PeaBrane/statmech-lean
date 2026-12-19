module

public import StatMech.CMR.Coalescence.Label

/-! Counting infinite components by their labels. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR.BK

variable {V α : Type*} {G : SimpleGraph V} {q : V → α} {x : V}

abbrev InfiniteComponents (G : SimpleGraph V) :=
  {c : G.ConnectedComponent // c.supp.Infinite}

def HasInfinite (G : SimpleGraph V) (q : V → α) (a : α) : Prop :=
  ∃ x, q x = a ∧ InfiniteAt G x

def ExactlyOneEach (G : SimpleGraph V) (q : V → α) : Prop :=
  ∀ a, ∃! c : G.ConnectedComponent, c.supp.Infinite ∧ ∀ x ∈ c.supp, q x = a

theorem infiniteAt_iff : InfiniteAt G x ↔ (G.connectedComponentMk x).supp.Infinite := by
  have h : {y | G.Reachable x y} = (G.connectedComponentMk x).supp := by
    ext y
    rw [Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      reachable_comm]
  rw [InfiniteAt, h]

theorem InfiniteAt.of_mem {c : G.ConnectedComponent} (hi : c.supp.Infinite)
    (hx : x ∈ c.supp) : InfiniteAt G x := by
  rw [infiniteAt_iff, show G.connectedComponentMk x = c from hx]
  exact hi

theorem Compatible.label_mem (hc : Compatible G q) {c : G.ConnectedComponent}
    (hx : x ∈ c.supp) {y : V} (hy : y ∈ c.supp) : q x = q y :=
  (hc.reachable (ConnectedComponent.exact
    ((c.mem_supp_iff y).mp hy |>.trans ((c.mem_supp_iff x).mp hx).symm)) rfl).1

theorem Compatible.exactlyOneEach (hc : Compatible G q)
    (hu : ∀ a, AtMostOne (colourGraph G q a)) (he : ∀ a, HasInfinite G q a) :
    ExactlyOneEach G q := by
  intro a
  obtain ⟨x, hx, hi⟩ := he a
  refine ⟨G.connectedComponentMk x, ⟨infiniteAt_iff.mp hi, fun y hy =>
    (hc.label_mem hy (show x ∈ (G.connectedComponentMk x).supp from rfl)).trans hx⟩, ?_⟩
  rintro c ⟨hc', hq⟩
  obtain ⟨y, hy⟩ := c.nonempty_supp
  rw [← show G.connectedComponentMk y = c from hy]
  exact ConnectedComponent.sound
    (hc.unique hu (.of_mem hc' hy) hi ((hq y hy).trans hx.symm))

/-- A genuine injection, so the cardinal bound also rules out infinitely
many components when there are only finitely many labels. -/
def Compatible.embedding (hc : Compatible G q) (hu : ∀ a, AtMostOne (colourGraph G q a)) :
    InfiniteComponents G ↪ α where
  toFun c := q c.val.nonempty_supp.choose
  inj' := by
    intro c d he
    have hx := c.val.nonempty_supp.choose_spec
    have hy := d.val.nonempty_supp.choose_spec
    apply Subtype.ext
    exact ((c.val.mem_supp_iff _).mp hx).symm.trans <|
      (ConnectedComponent.sound (hc.unique hu (.of_mem c.property hx)
        (.of_mem d.property hy) he)).trans ((d.val.mem_supp_iff _).mp hy)

theorem Compatible.card_eq (hc : Compatible G q) (hu : ∀ a, AtMostOne (colourGraph G q a))
    (he : ∀ a, HasInfinite G q a) : Nat.card (InfiniteComponents G) = Nat.card α := by
  have hs : Function.Surjective (hc.embedding hu) := by
    intro a
    obtain ⟨x, hx, hi⟩ := he a
    let c : InfiniteComponents G := ⟨G.connectedComponentMk x, infiniteAt_iff.mp hi⟩
    exact ⟨c, (hc.label_mem c.val.nonempty_supp.choose_spec (show x ∈ c.val.supp from rfl)).trans hx⟩
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(hc.embedding hu).injective, hs⟩)

end StatMech.CMR.BK
