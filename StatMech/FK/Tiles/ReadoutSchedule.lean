module

public import StatMech.FK.Tiles.CutDrawing
public import StatMech.FK.Tiles.StableReadout
import Mathlib.Data.List.OfFn

/-!
# From rounded axis paths to scheduled readouts

An address stores its cuts latest first. Decode it before comparing the surviving copies
or their reflection words. At a given address one safe seed suffices for all physical
readout tests. A table of grids, words and protected levels can supply the seed map.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.BoxFrame.Readout Diagram.Inventory AngularFamily

variable {J α β : Type} {M h d n : ℕ} {frame : BoxFrame M} {tag : frame.ι → Bool}
  {ds : List (BoxFrame.Seam M × Bool)} {x : J → ℤ} {guards : Set ℝ} {U : Projected}

namespace AngularFamily.Schedule

/-- The physical seams and sides of an address in chronological order. -/
def axisCuts (M : ℕ) (x : J → ℤ) (xs : List (CutId J × Bool)) :
    List (BoxFrame.Seam M × Bool) :=
  xs.reverse.map fun z ↦ (seam M x z.1, z.2)

/-- Store the normal axis of the seam, the first half, its coordinate and the chosen child. -/
def encode {m : ℕ} (v lower right : Fin m → Bool) (index : Fin m → J) :
    List (CutId J × Bool) :=
  (List.ofFn fun i ↦ ((!v i, lower i, index i), right i)).reverse

theorem axisCuts_encode {m : ℕ} (v lower right : Fin m → Bool) (index : Fin m → J)
    {c : Fin m → ℤ} (coords : ∀ i, x (index i) = c i) :
    axisCuts M x (encode v lower right index) = List.ofFn (latticeCuts M v lower right c) := by
  simp only [axisCuts, encode, List.reverse_reverse, List.map_ofFn, Function.comp_def, seam, coords]
  rfl

variable {a : Base J α h} {S : Schedule J α h d}
  {grid : Finset (β × Bool)} {words : ↥grid → List Bool}
  {e : ↥grid ↪ frame.Copies ds} {L : frame.Copies ds → ℤ × ℤ}

theorem trunk_of_axisCuts (frame : BoxFrame M) {xs : List (CutId J × Bool)}
    (path : axisCuts M x xs = ds) : trunk frame x xs = frame.follow ds := by
  rw [trunk_follow, ← path]
  rfl

variable (k : Diagonals J α h) (t : Logs J α h M)

/-- Reach the actual combination at the end of a chronological path, regardless of the
diagonal indices and feature logs that will be used below it. -/
theorem realizes_of_axisCuts (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (init : S.initial a = some U) :
    S.family.realizes (sums frame x k t) d (frame.follow ds).terms U := by
  rw [← path]
  exact S.realizes frame x k t ok home init

/-- Every witness of the final centers and every safe permutation of the selected
indices realizes the corresponding inventory in the scheduled graph. -/
theorem physical (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    (aligned : Aligned tag words e L) (seed : Seed tag ds words guards n S.gap U)
    (init : S.initial a = some U) :
    Physical tag e L guards (frame.follow ds) n d S.gap (S.family.realizes (sums frame x k t)) :=
  (aligned.physical_iff inj seed).mpr (realizes_of_axisCuts k t path ok home init)

/-- One possible selection at a base. Different bases can have different grids and guards. -/
structure Slot where
  Index : Type
  grid : Finset (Index × Bool)
  words : ↥grid → List Bool
  guards : Set ℝ

/-- Keep exactly the safe readouts. A missing slot or a failed selection yields no seed. -/
def initialMap (tag : frame.ι → Bool) (x : J → ℤ) (n : ℕ) (gap : ℝ)
    (slots : Base J α h → Option Slot) (a : Base J α h) : Option Projected := by
  classical
  exact if p : ∃ V, ∃ R, slots a = some R ∧
      Seed tag (axisCuts M x a.1.val) R.words R.guards n gap V then some p.choose else none

variable {slots : Base J α h → Option Slot} {gap : ℝ}

/-- Injective marker labels make the seed choice independent of witnesses and ordering. -/
theorem initialMap_spec (inj : Function.Injective tag) (path : axisCuts M x a.1.val = ds) :
    initialMap tag x n gap slots a = some U ↔
      ∃ R, slots a = some R ∧ Seed tag ds R.words R.guards n gap U := by
  subst ds
  unfold initialMap
  split
  next p =>
    obtain ⟨R, hr, seed⟩ := p.choose_spec
    constructor
    · intro eq
      exact ⟨R, hr, Option.some.inj eq ▸ seed⟩
    rintro ⟨R', hr', seed'⟩
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact congrArg some (seed.unique seed' inj)
  next hp =>
    exact ⟨fun eq ↦ by contradiction, fun hu ↦ (hp ⟨U, hu⟩).elim⟩

/-- A single table supplies the lattice condition on the whole reachable graph. -/
theorem initialMap_gridSeeds (inj : Function.Injective tag)
    (init : S.initial = initialMap tag x n S.gap slots) : S.family.GridSeeds n := by
  apply S.gridSeeds
  intro a V hv
  rw [init] at hv
  obtain ⟨_, _, seed⟩ := (initialMap_spec inj rfl).mp hv
  exact seed.onGrid

/-- An allowed selection with the stated margins produces a live seed at its own entry,
even if the selected grid is empty. Only the initial value at this base matters. -/
theorem initialMap_live {R : Slot} (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    (init : S.initial a = initialMap tag x n S.gap slots a) (pick : slots a = some R)
    {e : ↥R.grid ↪ frame.Copies ds} {L : frame.Copies ds → ℤ × ℤ}
    (aligned : Aligned tag R.words e L)
    (apart : ∀ i j, i ≠ j → 2 * S.gap < |intercept n (L i) - intercept n (L j)|)
    (vacant : ∀ z, ∀ y ∈ R.guards, 2 * S.gap < |intercept n (L (e z)) - y|) :
    ∃ U, Seed tag ds R.words R.guards n S.gap U ∧ S.initial a = some U ∧
      S.family.Live (entry a) d U := by
  have pos : 0 < S.gap := by linarith only [S.pos, S.small]
  obtain ⟨V, seed, _⟩ := aligned.existsUnique_seed inj pos apart vacant
  have chosen := init.trans ((initialMap_spec inj path).mpr ⟨_, pick, seed⟩)
  exact ⟨V, seed, chosen, S.start ok home chosen⟩

end AngularFamily.Schedule

namespace TorusStencil.Pattern
open Fold AngularFamily.Schedule

variable {lam c₀ base X τ δ γ gap : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {b p : ProbePair} {solid : ℝ → ℝ → Prop} {q : List Bool} {u : List ℕ}

/-- The actual preliminary and terminal cuts fit a nonempty bounded address. The
coordinate alphabet need only represent signed integers in the prescribed chart. -/
theorem PathTests.axis_word {c : List Bool → ℤ} {cs : List (BoxFrame.Seam M × Bool)}
    {probe : ProbePair} {K : ℕ} {job : (q, u, none) ∈ T.plan.jobs}
    (tests : T.PathTests D base p X q u job n K τ gap probe (branchCuts (rowSeams M c) q ++ cs))
    (ht : (T.rows D base).Realizes T.plan.fixed.s)
    (near : CloseRows (T.rows D base) (T.rows D base).seam n τ c)
    (f : Follows n τ (T.terminal D base p X q u) cs)
    (cover : ∀ z : ℤ, |z| ≤ K → ∃ i, x i = z) :
    ∃ w : Words (CutId J × Bool) T.axisDepth, w.val ≠ [] ∧
      axisCuts M x w.val = branchCuts (rowSeams M c) q ++ cs := by
  obtain ⟨right, a, b, hf, ha, hb, path⟩ := T.integerPaths ht job near f
  obtain ⟨hA, hB, _⟩ := tests right a b hf ha hb path
  have exists_index (i) : ∃ j, x j = Fin.append a b i := by
    apply cover
    cases i using Fin.addCases with
    | left l => rw [Fin.append_left]; exact hA l
    | right l => rw [Fin.append_right]; exact hB l
  choose index coords using exists_index
  have dec := axisCuts_encode (M := M)
    (SplitHistories.axes (T.markerRows D base q).length (T.markerCuts p X u).length)
    (Fin.append (fun _ ↦ true) (fun _ ↦ true)) (Fin.append right (fun _ ↦ false)) index coords
  have len := congrArg List.length (dec.trans path.symm)
  simp only [axisCuts, List.length_map, List.length_reverse, List.length_append,
    length_branchCuts, ← f.length_eq, T.terminal_length] at len
  have hq : q.length ≤ T.plan.fixed.s := by simpa using ht.depth (q, u, none) job
  have bound : T.plan.d + (T.plan.schedule (T.winner u)).n ≤ T.plan.stageBound := by
    unfold SlabPlan.stageBound
    apply Nat.add_le_add_left
    cases T.winner u
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine ⟨⟨_, len.le.trans (Nat.add_le_add hq bound)⟩, ?_, dec.trans path.symm⟩
  intro eq
  have pos := Nat.add_pos_right q.length
    (Nat.add_pos_right T.plan.d (T.plan.schedule (T.winner u)).n_pos)
  exact pos.ne' (len.symm.trans (congrArg List.length eq))

namespace GridHistories

variable {r : ℕ} {a : Base J α h} {S : Schedule J α h T.plan.fixed.d}
  (H : T.GridHistories D base b p X (T.plan.menuTolerance T.plan.fixed.s) solid q u δ γ)
  (k : Diagonals J α h) (t : Logs J α h M)

/-- Grid selection at the axis terminal, with both reflection words in physical order. -/
def slot (guards : Set ℝ) : Slot where
  Index := _
  grid := T.grid p X u
  words z := List.ofFn (H.history z).row ++ List.ofFn (H.history z).column
  guards := guards

/-- One aligned seed at an enabled address proves the terminal exterior test. -/
theorem exterior_of_schedule (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    {e : ↥(T.grid p X u) ↪ frame.Copies ds} {L : frame.Copies ds → ℤ × ℤ}
    (aligned : Aligned tag (H.slot guards).words e L)
    (vacant : ∀ z, ∀ y ∈ guards, 2 * S.gap < |intercept n (L (e z)) - y|)
    (seed : Seed tag ds (H.slot guards).words guards n S.gap U) (init : S.initial a = some U) :
    Exterior H frame tag ds n r τ S.gap (S.family.realizes (sums frame x k t)) :=
  H.exterior_of_seed inj aligned vacant seed (realizes_of_axisCuts k t path ok home init)

/-- With the table in place the spacing comes from the exterior test itself. Only
the extra guarded levels have to be checked against the selected copies. -/
theorem exterior_of_slots {slots : Base J α h → Option Slot}
    (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    (init : S.initial a = initialMap tag x n S.gap slots a) (pick : slots a = some (H.slot guards))
    (vacant : ∀ (e : ↥(T.grid p X u) ↪ frame.Copies ds) (L : frame.Copies ds → ℤ × ℤ),
      Aligned tag (H.slot guards).words e L →
      ∀ z, ∀ y ∈ guards, 2 * S.gap < |intercept n (L (e z)) - y|) :
    Exterior H frame tag ds n r τ S.gap (S.family.realizes (sums frame x k t)) := by
  intro L e center central _ kind bits apart _
  have aligned : Aligned tag (H.slot guards).words e L := ⟨center, central, kind, bits⟩
  have clear := vacant e L aligned
  obtain ⟨_, seed, chosen, _⟩ := initialMap_live path ok home inj init pick aligned apart clear
  exact ⟨guards, clear, physical k t path ok home inj aligned seed chosen⟩

end GridHistories
end TorusStencil.Pattern
end StatMech.Tiles
