module

public import StatMech.Percolation.Encounter
import Mathlib.Data.Set.Function

/-!
# Disjoint trifurcation sets leave many infinite pieces

A finite set `F` of vertices is a trifurcation set of a graph `G` if it is connected inside `G` and
its removal leaves at least three infinite pieces of one component. The Burton–Keane argument
bounds the number of disjoint trifurcation sets in a box by the size of its boundary. Here the same
count gives the infinite pieces themselves: if disjoint trifurcation sets are contained in a finite
set `W`, then the removal of `W` leaves at least as many infinite components that are adjacent
to `W`.
-/

@[expose] public section
noncomputable section
open SimpleGraph

namespace StatMech.CMR.BK

variable {V I : Type*} {G H : SimpleGraph V} {B C : Finset V}

theorem exterior_exterior (h : B ⊆ C) : exterior (exterior G B) C = exterior G C := by
  ext x y
  exact ⟨fun hxy ↦ ⟨hxy.1.1, hxy.2⟩,
    fun hxy ↦ ⟨⟨hxy.1, fun hx ↦ hxy.2.1 (h hx), fun hy ↦ hxy.2.2 (h hy)⟩, hxy.2⟩⟩

/-- Let `F i`, `i ∈ S`, be disjoint trifurcation sets of `G`, all contained in a finite set `W`.
After removal of `W` there are at least as many infinite components that are adjacent to `W` in `G`:
the set `T` contains one point next to `W` for each of them. -/
theorem exists_infinite_pieces [H.LocallyFinite] (hG : G ≤ H)
    (S : Finset I) (F : I → Finset V) {W : Finset V} (hW : ∀ i ∈ S, F i ⊆ W)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j))
    (hc : ∀ i ∈ S, ConnectedInside G (F i)) (he : ∀ i ∈ S, ¬ TwoEnds G (F i)) :
    ∃ T : Finset V, S.card ≤ T.card ∧
      (∀ x ∈ T, Boundary G W x ∧ InfiniteAt (exterior G W) x) ∧
      (T : Set V).Pairwise fun x y ↦ ¬ (exterior G W).Reachable x y := by
  let R : Set V := {b | Boundary G W b ∧ InfiniteAt (exterior G W) b}
  have hR : R.Finite := (boundary_finite H W).subset fun b hb ↦
    ⟨hb.1.1, hb.1.2.imp fun _ h ↦ ⟨h.1, hG h.2⟩⟩
  obtain ⟨T, hTR, hT⟩ := R.exists_subset_bijOn (exterior G W).connectedComponentMk
  have hf := hR.subset hTR
  refine ⟨hf.toFinset, ?_, fun x hx ↦ hTR (hf.mem_toFinset.mp hx), ?_⟩
  · cases isEmpty_or_nonempty V with
    | inl hv =>
      have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        he i hi fun x ↦ isEmptyElim x
      simp [h]
    | inr hv =>
      refine Encounter.count S F _ hd hc fun i hi ↦
        Encounter.separates_of_terminals (he i hi) fun x hx ⟨b, hb, hxb⟩ ↦ ?_
      obtain ⟨y, hxy, hy⟩ := hx.exterior_piece ((exterior_le G (F i)).trans hG) W
      rw [exterior_exterior (hW i hi)] at hy
      have hyb : G.Reachable y b := (hxy.mono (exterior_le G (F i))).symm.trans hxb
      obtain ⟨c, hc', hyc⟩ := hy.touches le_rfl (hW i hi hb) hyb
      obtain ⟨t, ht, htc⟩ := hT.surjOn ⟨c, ⟨hc', hy.of_reachable hyc⟩, rfl⟩
      have hyt := hyc.trans (ConnectedComponent.exact htc).symm
      exact ⟨t, hf.mem_toFinset.mpr ht, ⟨b, hb, (hyt.mono (exterior_le G W)).symm.trans hyb⟩,
        hxy.trans (hyt.mono (Encounter.exterior_mono (hW i hi)))⟩
  · intro x hx y hy hne hr
    exact hne (hT.injOn (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy)
      (ConnectedComponent.sound hr))

end StatMech.CMR.BK
