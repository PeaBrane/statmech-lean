module

public import StatMech.Potts.FreeRC

/-!
# Free square boxes in the full lattice

Extend a finite configuration by closing every other edge. The extension is unchanged by
enlarging the box with closed bonds. The open cluster of each box vertex in the full lattice
is exactly the image of its finite network cluster.
-/

@[expose] public section
noncomputable section
open Classical

namespace StatMech.ThreeState.SquareBox
open Network

/-- Keep exactly the selected bonds, forgetting the east or north orientation. -/
def globalBonds (r : ℕ) (A : Finset (Edge r)) : squareLattice.edgeSet → Bool :=
  fun e ↦ decide (∃ f ∈ A, s(f.val.1.val, f.val.2.val) = e.val)

theorem globalBonds_mono (r : ℕ) : Monotone (globalBonds r) := by
  intro A B h e
  simp only [globalBonds, Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨f, hf, hfe⟩
  exact ⟨f, h hf, hfe⟩

theorem globalBonds_step (r : ℕ) (A : Finset (Edge r)) :
    globalBonds (r + 1) (A.map (edge r)) = globalBonds r A := by
  funext e
  simp only [globalBonds, decide_eq_decide]
  constructor
  · rintro ⟨f, hf, hfe⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hf
    exact ⟨g, hg, hfe⟩
  rintro ⟨g, hg, hge⟩
  exact ⟨edge r g, Finset.mem_map.mpr ⟨g, hg, rfl⟩, hge⟩

theorem global_adj (r : ℕ) (A : Finset (Edge r)) (x y : ℤ × ℤ) :
    (openGraph squareLattice (globalBonds r A)).Adj x y ↔
      ∃ e ∈ A, s(e.val.1.val, e.val.2.val) = s(x, y) := by
  rw [openGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, h⟩, _⟩
    exact of_decide_eq_true h
  rintro ⟨e, he, hxy⟩
  have h : s(x, y) ∈ squareLattice.edgeSet := by
    rw [← hxy]
    exact forward_adj e.property
  refine ⟨⟨h, ?_⟩, (squareLattice.mem_edgeSet.mp h).ne⟩
  exact decide_eq_true ⟨e, he, hxy⟩

/-- Every reachable site has a representative in the same finite cluster, and conversely. -/
theorem global_reachable_iff (r : ℕ) (A : Finset (Edge r)) (x : Vertex r) (y : ℤ × ℤ) :
    (openGraph squareLattice (globalBonds r A)).Reachable x.val y ↔
      ∃ z : Vertex r, z.val = y ∧ (net r).Linked A x z := by
  constructor
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact ⟨x, rfl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨z, rfl, hxz⟩ := ih
      obtain ⟨e, he, heq⟩ := (global_adj r A _ _).mp hadj
      rcases Sym2.eq_iff.mp heq with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · obtain rfl : e.val.1 = z := Subtype.ext hs
        exact ⟨e.val.2, ht, Eq.trans hxz ((net r).edge_linked A he)⟩
      · obtain rfl : e.val.2 = z := Subtype.ext ht
        exact ⟨e.val.1, hs, Eq.trans hxz (Eq.symm ((net r).edge_linked A he))⟩
  rintro ⟨z, rfl, hxz⟩
  apply SimpleGraph.ConnectedComponent.exact
  refine (net r).eq_of_compatible A
    (σ := fun w ↦ (openGraph squareLattice (globalBonds r A)).connectedComponentMk w.val) ?_ hxz
  intro e he
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact (global_adj r A _ _).mpr ⟨e, he, rfl⟩

theorem global_reachable (r : ℕ) (A : Finset (Edge r)) (x y : Vertex r) :
    (openGraph squareLattice (globalBonds r A)).Reachable x.val y.val ↔
      (net r).Linked A x y := by
  rw [global_reachable_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩
    exact (Subtype.ext hz : z = y) ▸ hxz
  exact fun h ↦ ⟨y, rfl, h⟩

theorem not_global_reachable_of_notMem (r : ℕ) (A : Finset (Edge r)) (x : Vertex r)
    {y : ℤ × ℤ} (hy : y ∉ box r) :
    ¬(openGraph squareLattice (globalBonds r A)).Reachable x.val y := by
  rw [global_reachable_iff]
  rintro ⟨z, rfl, _⟩
  exact hy z.property

end StatMech.ThreeState.SquareBox
