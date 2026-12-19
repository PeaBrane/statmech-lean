module

public import StatMech.CMR.Coalescence

/-! Changing coordinates preserves component size and uniqueness. -/
@[expose] public section
noncomputable section
open SimpleGraph StatMech.CMR.BK
namespace StatMech.InvariantTail

variable {V : Type*} {G H : SimpleGraph V}

def shiftIso [AddGroup V] (t : V) (h : ∀ x y, G.Adj x y ↔ H.Adj (x + t) (y + t)) :
    G ≃g H :=
  ⟨Equiv.addRight t, fun {x y} => (h x y).symm⟩

theorem infiniteAt_iff (e : G ≃g H) (x : V) : InfiniteAt H (e x) ↔ InfiniteAt G x := by
  have he : e ⁻¹' {y | H.Reachable (e x) y} = {y | G.Reachable x y} := by
    ext y
    exact Iso.reachable_iff
  unfold InfiniteAt
  rw [← he]
  exact ⟨fun hs => hs.preimage fun y _ => e.surjective y,
    fun hs hf => hs (hf.preimage e.injective.injOn)⟩

private theorem atMostOne_of_iso (e : G ≃g H) (h : AtMostOne H) : AtMostOne G :=
  fun x y hx hy => Iso.reachable_iff.mp <|
    h (e x) (e y) ((infiniteAt_iff e x).mpr hx) ((infiniteAt_iff e y).mpr hy)

theorem atMostOne_iff (e : G ≃g H) : AtMostOne H ↔ AtMostOne G :=
  ⟨atMostOne_of_iso e, atMostOne_of_iso e.symm⟩

end StatMech.InvariantTail
