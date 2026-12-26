module

public import StatMech.FK.Tiles.Discarded
public import StatMech.FK.Tiles.FrozenMenus

/-!
# Placing a single rounded tree

The preliminary seams are shared by all branches. At each terminal word it
suffices to read one retained path and check the leaf estimate on each sibling
discarded along that path. No alternative rounding needs a readout.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.MarkerChart.Window.FrozenMenu
open Fold TorusStencil Diagram Diagram.BoxFrame Diagram.Inventory

variable {lam c₀ X G B g : ℝ} {K : Set ProbePair} {levels walls : Finset ℝ}
  {P : ProbeBands K levels walls X G} {W : Window P} {hB : 0 ≤ B} {hg : 0 < g}
  {J : Type*} {R : Finset SecondaryGaps.Run} {A : Bool → Finset ℝ}
  {T : Pattern lam c₀} {guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card}
  {U : Set (ProbePair × T.CutVector)} (m : W.FrozenMenu hB hg R A T guards U)
  {M : ℕ}

/-- One table of row seams and one continuation per terminal job. The predicate
`L` tests the actual discarded products before any empty inventory is assigned. -/
structure ChosenPlacement (root : BoxFrame M) (tag : root.ι → Bool) (r n : ℕ) (gap σ : ℝ)
    (realizes : ℕ → Comb M → Projected → Prop) (L : Comb M → Prop) where
  rows : List Bool → ℤ
  close : CloseRows (T.rows m.D (-W.R)) (T.sharedRow m.D (-W.R) m.v) n σ rows
  split : ∀ {h u j}, (h, u, some j) ∈ T.plan.jobs →
    (root.node (rowSeams M rows) h).Clear r (rowSeams M rows h)
  ends : ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
    let y := root.node (rowSeams M rows) q
    ∃ cs, Follows n σ (T.sharedPath m.v q u) cs ∧ y.Free r L cs ∧
      Nonempty (root.Readout tag (branchCuts (rowSeams M rows) q ++ cs)
        (y.follow cs) n T.plan.fixed.d gap realizes (T.grid m.p X u))

variable {m} {root : BoxFrame M} {tag : root.ι → Bool} {r n : ℕ} {gap σ : ℝ}
  {realizes : ℕ → Comb M → Projected → Prop} {L : Comb M → Prop}

/-- Use the selected cuts for the entire slab plan. The retained inventory still
comes from the original realization relation, even when its label list is empty. -/
def ChosenPlacement.placed (z : m.ChosenPlacement root tag r n gap σ realizes L) :
    T.plan.Placed r root.terms (Projected.live (Projected.withStops realizes T.plan.fixed.d L) gap)
    where
  high := m.fit.once true
  low := m.fit.once false
  apart := m.fit.disjoint
  root := root
  start := rfl
  seam := rowSeams M z.rows
  split := z.split
  finish := by
    intro q u job
    obtain ⟨cs, follows, free, ⟨read⟩⟩ := z.ends job
    obtain ⟨xs, labels, V, live, safe, tags⟩ := read.start
    refine ⟨T.winner u, (m.p (T.winner u)).1, X, xs, cs, labels, ?_,
      Projected.free_withStops read.pos free, V, .inl live, safe, tags⟩
    rw [← follows.length_eq, Pattern.sharedPath, List.length_map, List.length_range]
    rfl

end StatMech.Tiles.MarkerChart.Window.FrozenMenu
