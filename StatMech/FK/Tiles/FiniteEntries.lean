module

public import StatMech.FK.Tiles.EntryTable
public import StatMech.FK.Tiles.PoolSubsequence
public import StatMech.FK.Tiles.FrozenPlacement

/-!
# One schedule for a sequence of torus periods

Fix the mesh and finite alphabets first. Each period can have its own table,
with its own legal paths and placement tests. Pass to a subsequence where
the whole table agrees, including all listed discards. Only full-depth
readouts enter the placement test, including under the premise of a free path.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.Inventory

namespace AngularFamily.Schedule

variable {J α : Type} {M h d n r : ℕ} {g : ℝ}

/-- One row supplies both the terms and the seed, before generating any descendants. -/
def Table.readout (A : Table J α h) (V : α → Projected) (B : BoxFrame M) (x : J → ℤ)
    (C : Comb M) (U : Projected) : Prop :=
  ∃ a ∈ A, C = (B.follow (route x a)).terms ∧ U = V a.2

/-- At fixed mesh a different legal table at each period suffices.
The finite alphabets and the interpretation of their labels are common.
The predicate `P` can check the chosen paths, including actual discards. -/
theorem of_finite_entries [Finite J] [Finite α] {N : ℕ → ℕ} [∀ j, NeZero (N j)]
    (V : α → Projected) (B : ∀ j, BoxFrame (N j)) (x : ℕ → J → ℤ)
    (I : ∀ j, AxisInventory (N j)) (hg : 0 < g) (m : Scale n r g)
    (P : ∀ j, (Comb (N j) → Projected → Prop) → Prop)
    (ok : ∀ᶠ j in atTop, ∃ A : Table J α h,
      A.Valid V (B j) (x j) (I j) n r d g ∧ P j (A.readout V (B j) (x j))) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ S : Schedule J (Option α) h d,
      S.gap = g ∧ S.Fine n r ∧ ∀ j,
      S.Entries (B (f j)) (x (f j)) (I (f j)) n r ∧
      (∀ xs i, xs.length < h → S.enabled xs i →
        (trunk (B (f j)) (x (f j)) xs).Clear r (seam (N (f j)) (x (f j)) i)) ∧
      P (f j) (S.family.realizes
        (fun p ↦ (S.frame (B (f j)) (x (f j)) (I (f j)) n p).terms) d) := by
  let : Finite (Table J α h) := Table.finite
  obtain ⟨A, often⟩ := frequently_exists.mp ok.frequently
  obtain ⟨f, hf, a⟩ := extraction_of_frequently_atTop often
  let S := A.schedule V d hg m
  refine ⟨f, hf, S, rfl, (a 0).1.fine hg m, fun j ↦ ?_⟩
  obtain ⟨valid, hp⟩ := a j
  refine ⟨valid.entries hg m, valid.clear_enabled hg m, ?_⟩
  have same : S.family.realizes
      (fun p ↦ (S.frame (B (f j)) (x (f j)) (I (f j)) n p).terms) d =
      A.readout V (B (f j)) (x (f j)) :=
    funext fun _ ↦ funext fun _ ↦ propext (valid.realizes_iff hg m)
  rwa [same]

end AngularFamily.Schedule

namespace MarkerChart.Window.FrozenMenu
open Fold TorusStencil

variable {lam c₀ X G B g σ : ℝ} {K : Set ProbePair} {levels walls : Finset ℝ}
  {P : ProbeBands K levels walls X G} {W : Window P} {hB : 0 ≤ B} {hg : 0 < g}
  {J : Type*} {R : Finset SecondaryGaps.Run} {A : Bool → Finset ℝ}
  {T : Pattern lam c₀} {guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card}
  {U : Set (ProbePair × T.CutVector)} {m : W.FrozenMenu hB hg R A T guards U}
  {n M r b : ℕ} {root : BoxFrame M} {tag : root.ι → Bool} {gap : ℝ}
  {solid : ℝ → ℝ → Prop} {F H : ℕ → Comb M → Projected → Prop}

/-- The menu consults only the full-depth relation. Equality at this depth
preserves both the discarded leaves and the domain of the exterior tests. -/
theorem Checks.congr (ok : m.Checks root tag r b n gap σ F solid)
    (same : F T.plan.fixed.d = H T.plan.fixed.d) :
    m.Checks root tag r b n gap σ H solid := by
  refine ⟨ok.clear, ?_⟩
  have endF := ok.ends
  simp only [Projected.live, Pattern.Exterior, Readout.Physical, same] at endF ⊢
  exact endF

end MarkerChart.Window.FrozenMenu
end StatMech.Tiles
