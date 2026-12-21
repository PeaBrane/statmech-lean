module

public import StatMech.Potts.WiredCut

/-! Splicing open arms across a wired separator. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network.WiredCut

variable {V E : Type*} {G : Network V E} (C : G.WiredCut)

/-- An open path between two sets of vertices. -/
def Arm (G : Network V E) (S T : Set V) (A : Finset E) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, G.Linked A x y

/-- Two colorings agreeing on the wired cluster can be joined along the cut. -/
private theorem eq_across_cut {A B : Finset E} {x y : V} {α : Type*}
    (hw : C.Wired B) (hx : x ∈ C.inside) (hy : y ∉ C.inside) (hxy : G.Linked A x y)
    (f g : V → α) (hf : G.Compatible (A ∩ C.edges) f) (hg : G.Compatible (A \ C.edges) g)
    (hfg : ∀ v, G.Linked (B \ C.edges) v C.anchor → f v = g v) : f x = g y := by
  have h : G.Compatible A (fun v ↦ if v ∈ C.inside then f v else g v) := by
    intro e he
    by_cases hi : e ∈ C.edges
    · have match_at (v : V) (h : v ∉ C.inside → G.Linked (B \ C.edges) v C.anchor) :
          (if v ∈ C.inside then f v else g v) = f v :=
        ite_eq_left_iff.mpr fun hv ↦ (hfg v (h hv)).symm
      simpa only [match_at _ (hw e hi).1, match_at _ (hw e hi).2] using
        hf e (mem_inter.mpr ⟨he, hi⟩)
    · simpa only [ite_eq_right (C.exterior e hi).1, ite_eq_right (C.exterior e hi).2] using
        hg e (mem_sdiff.mpr ⟨he, hi⟩)
  simpa only [ite_eq_left hx, ite_eq_right hy] using G.eq_of_compatible A h hxy

/-- The arm in A supplies an inside connection and the arm in B supplies the outside
connection. Their starting vertices in S may differ. -/
theorem arm_splice {A B : Finset E} {S T U : Set V}
    (hs : S ⊆ C.inside) (ht : Disjoint T C.inside) (hu : Disjoint U C.inside)
    (hw : C.Wired B) (ha : Arm G S T A) (hb : Arm G S U B) : Arm G S U (C.splice A B) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := ha
  obtain ⟨z, hz, u, hu', hzu⟩ := hb
  let f := G.block (C.splice A B)
  let g := fun _ : V ↦ f C.anchor
  have agree (v : V) (h : G.Linked (B \ C.edges) v C.anchor) : f v = g v :=
    G.linked_mono _ subset_union_right h
  have hin := C.eq_across_cut hw (hs hx) (Set.disjoint_left.mp ht hy) hxy f g
    (fun _ he ↦ G.edge_linked _ (mem_union_left _ he)) (fun _ _ ↦ rfl) agree
  have hout := C.eq_across_cut hw (hs hz) (Set.disjoint_left.mp hu hu') hzu g f
    (fun _ _ ↦ rfl) (fun _ he ↦ G.edge_linked _ (mem_union_right _ he))
    (fun v h ↦ (agree v h).symm)
  exact ⟨x, hx, u, hu', hin.trans hout⟩

end StatMech.Network.WiredCut
