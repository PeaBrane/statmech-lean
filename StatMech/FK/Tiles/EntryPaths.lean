module

public import StatMech.FK.Tiles.ChosenPlacement
public import StatMech.FK.Tiles.FiniteEntries
public import StatMech.FK.Tiles.FiniteGuards

/-!
# One physical entry per terminal job

Use the clear preliminary cuts and one retained path for each job.
The ordered readout provides the candidate labels. Trim its guard set
only after the diagonal tests have been supplied. The resulting table
contains one row per job, allowing identical rows to coincide. It works
with the finite-alphabet selection across periods.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Fold TorusStencil Diagram Diagram.BoxFrame Diagram.Inventory
open Diagram.Inventory.Projected AngularFamily AngularFamily.Schedule

private theorem past_of_menu {M r s : ℕ} {root : BoxFrame M}
    {cut : List Bool → BoxFrame.Seam M} {f g : ℕ → Bool} {q : List Bool} {u : List ℕ}
    {x : ℝ} {jobs : List (Request ℕ)} (menu : Menu f g q u x s jobs)
    (past : Trace.ClearPast root r cut q)
    (split : ∀ {h w j}, (h, w, some j) ∈ jobs → (root.node cut h).Clear r (cut h)) :
    ∀ {p v}, (p, v, none) ∈ jobs → Trace.ClearPast root r cut p := by
  induction menu with
  | stop =>
    intro p v job
    simp only [List.mem_singleton, Prod.mk.injEq] at job
    rwa [job.1]
  | @split q u j _ _ _ _ _ _ _ _ _ _ left right =>
    have ok := split (h := q) (w := u) (j := j) List.mem_cons_self
    intro p v job
    rcases List.mem_append.mp (List.mem_of_ne_of_mem (by simp) job) with h | h
    · exact left ⟨past, ok⟩ (fun a ↦ split (List.mem_cons_of_mem _ (List.mem_append_left _ a))) h
    exact right ⟨past, ok⟩ (fun a ↦ split (List.mem_cons_of_mem _ (List.mem_append_right _ a))) h

/-- The full-depth relation must cover all the requested uses in the placement.
It may have other realizations. The real leaf predicate pays for discarded children. -/
def TorusStencil.Pattern.Accepts {lam c₀ : ℝ} (T : Pattern lam c₀) {M : ℕ}
    (root : BoxFrame M) (r : ℕ) (gap : ℝ) (L : Comb M → Prop)
    (rel : Comb M → Projected → Prop) : Prop :=
  ∀ R : ℕ → Comb M → Projected → Prop, (∀ N U, rel N U → R T.plan.fixed.d N U) →
    Nonempty (T.plan.Placed r root.terms
      (Projected.live (withStops R T.plan.fixed.d L) gap))

namespace MarkerChart.Window.FrozenMenu
variable {lam c₀ X G B g : ℝ} {K : Set ProbePair} {levels walls : Finset ℝ}
  {P : ProbeBands K levels walls X G} {W : Window P} {hB : 0 ≤ B} {hg : 0 < g}
  {J : Type*} {R : Finset SecondaryGaps.Run} {A : Bool → Finset ℝ}
  {T : Pattern lam c₀} {guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card}
  {U : Set (ProbePair × T.CutVector)} (m : W.FrozenMenu hB hg R A T guards U)
  {M : ℕ} {ι : Type}

/-- Each terminal test concerns the actual diagram at that path. The bound on signed
grid rows and the cut alphabet can depend on the mesh but must be fixed across periods. -/
structure EntryPaths (root : BoxFrame M) (tag : root.ι → Bool) (r n : ℕ) (gap σ : ℝ)
    (L : Comb M → Prop) (x : ι → ℤ) (I : AxisInventory M) (h k : ℕ) where
  rows : List Bool → ℤ
  close : CloseRows (T.rows m.D (-W.R)) (T.sharedRow m.D (-W.R) m.v) n σ rows
  split : ∀ {q u j}, (q, u, some j) ∈ T.plan.jobs →
    (root.node (rowSeams M rows) q).Clear r (rowSeams M rows q)
  ends : ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
    let cut := rowSeams M rows
    let y := root.node cut q
    ∃ cs, Follows n σ (T.sharedPath m.v q u) cs ∧ y.Free r L cs ∧
      let ds := branchCuts cut q ++ cs
      (∃ w : Words (CutId ι × Bool) h, w.val ≠ [] ∧ axisCuts M x w.val = ds) ∧
      Nonempty (root.Readout tag ds (y.follow cs) n T.plan.fixed.d gap
        (fun _ _ V ↦ Ready (root.follow ds) V n r T.plan.fixed.d (bandRows n gap)
          (I.follow ds).logs ∧ ∀ z, V.GridRow n z → |z| ≤ (k : ℤ)) (T.grid m.p X u))

variable {m} {root : BoxFrame M} {tag : root.ι → Bool} {r n h k : ℕ} {gap σ : ℝ}
  {L : Comb M → Prop} {x : ι → ℤ} {I : AxisInventory M}

/-- Construct the table. It need not contain any alternative order or rounding. -/
theorem EntryPaths.table [NeZero M] (z : m.EntryPaths root tag r n gap σ L x I h k) :
    ∃ H : Table ι (GridCode n k) h,
      H.Valid GridCode.decode root x I n r T.plan.fixed.d gap ∧
      T.Accepts root r gap L (H.readout GridCode.decode root x) := by
  let cut := rowSeams M z.rows
  have menu := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at menu
  have past : ∀ {q u}, (q, u, none) ∈ T.plan.jobs → Trace.ClearPast root r cut q :=
    past_of_menu menu (by trivial) z.split
  let job := {p : List Bool × List ℕ // (p.1, p.2, none) ∈ T.plan.jobs}
  let good := fun a : Base ι (GridCode n k) h ↦
    a.1.val ≠ [] ∧ root.ClearAlong r (route x a) ∧
    Ready (root.follow (route x a)) a.2.decode n r T.plan.fixed.d (bandRows n gap)
      (I.follow (route x a)).logs
  have pick (j : job) : ∃ a : Base ι (GridCode n k) h, good a ∧
      ∃ cs : List (BoxFrame.Seam M × Bool),
        let u := j.val.2
        let i := T.winner u
        cs.length = T.plan.d + (T.plan.schedule i).n ∧
        (root.node cut j.val.1).Free r L cs ∧
        route x a = branchCuts cut j.val.1 ++ cs ∧ a.2.decode.Safe gap ∧
        CandidateLabels T.f T.g (X - (T.cells i).H) (T.cells i).H (T.cells i).width
          (m.p i).1 ((T.plan.schedule i).cuts (m.p i).1 X) T.plan.k T.plan.d u
          (a.2.decode.copies.map Prod.snd) := by
    obtain ⟨⟨q, u⟩, hj⟩ := j
    obtain ⟨cs, follows, free, ⟨w, ne, eq⟩, ⟨read⟩⟩ := z.ends hj
    obtain ⟨xs, labels, V, ⟨ready, bound⟩, safe, tags⟩ := read.start
    obtain ⟨centers⟩ := ready.centers
    obtain ⟨code, decode⟩ := safe.exists_gridCode_trimGuards bound centers.onGrid
    let a : Base ι (GridCode n k) h := (w, code)
    have path : route x a = branchCuts cut q ++ cs := eq
    have codeEq : a.2.decode = V.trimGuards n k := decode
    refine ⟨a, ⟨ne, ?_, ?_⟩, cs, ?_, free, path, ?_, ?_⟩
    · rw [path]
      exact (past hj).clearAlong free.clearAlong
    · rw [path, codeEq]
      exact ready.trimGuards bound
    · rw [← follows.length_eq, Pattern.sharedPath, List.length_map, List.length_range]
      rfl
    · rw [codeEq]
      exact safe.trimGuards n k
    · rw [codeEq, trimGuards_copies, tags]
      exact labels
  choose a ha using pick
  refine ⟨Set.range a, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (ha j).1.1
  · rintro _ ⟨j, rfl⟩
    exact (ha j).1.2.1
  · rintro _ ⟨j, rfl⟩
    exact (ha j).1.2.2
  intro rel incl
  refine ⟨⟨m.fit.once true, m.fit.once false, m.fit.disjoint, root, rfl, cut, z.split, ?_⟩⟩
  intro q u hq
  let j : job := ⟨(q, u), hq⟩
  obtain ⟨cs, len, free, path, safe, labels⟩ := (ha j).2
  refine ⟨T.winner u, (m.p (T.winner u)).1, X, _, cs, labels, len,
    free_withStops safe.pos free, (a j).2.decode, .inl (incl _ _ ?_), safe, rfl⟩
  refine ⟨a j, Set.mem_range_self _, ?_, rfl⟩
  rw [path, node_follow]

end MarkerChart.Window.FrozenMenu
end StatMech.Tiles
