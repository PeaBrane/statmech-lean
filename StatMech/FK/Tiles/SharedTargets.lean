module

public import StatMech.FK.Tiles.CutNumbering
public import StatMech.FK.Tiles.LatticeMenu
public import StatMech.FK.Tiles.SecondaryGaps

/-!
# Perturbing the actual row and terminal cuts

Use one real variable for each interior seam or terminal step. Reading the vector
back gives the targets of the rounding procedure, with a common positive reserve.
The terminal flags in a target describe axes, while the flags in a cut path
describe the side retained.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Filter Metric Topology SecondaryGaps

variable {lam c₀ : ℝ} (T : Pattern lam c₀) (D : CellChart ℕ) (base : ℝ) (p : ProbePair) (X : ℝ)

/-- A single shared variable for each requested cut. -/
abbrev CutVector := Fin T.plan.cutKeys.card → ℝ

/-- The terminal word at a requested leaf, defaulting to the empty list elsewhere. -/
def leafWord (h : List Bool) : List ℕ := by
  classical
  exact if e : ∃ u, (h, u, none) ∈ T.plan.jobs then e.choose else []

theorem leafWord_eq {h u} (hu : (h, u, none) ∈ T.plan.jobs) : T.leafWord h = u := by
  have m := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at m
  have e : ∃ v, (h, v, none) ∈ T.plan.jobs := ⟨u, hu⟩
  rw [leafWord, dite_eq_left e]
  exact congrArg (fun z ↦ z.2.1) (List.inj_on_of_nodup_map m.histories_nodup e.choose_spec hu rfl)

/-- Coordinates of the prescribed seams and the full end and abscissa schedules. -/
def nominalCuts : T.CutVector :=
  T.plan.cutValues (T.rows D base).seam fun h j ↦
    ((T.terminal D base p X h (T.leafWord h))[j]?.getD (false, 0)).2

/-- Read a shared row coordinate. Unsplit leaves keep the nominal value since
the rounding procedure also asks for a bound at unused row positions. -/
def sharedRow (c : T.CutVector) (h : List Bool) : ℝ := by
  classical
  exact if T.plan.RequestsCut h 0 then c (T.plan.cutId h 0) else (T.rows D base).seam h

theorem sharedRow_split (c : T.CutVector) {h u k} (hk : (h, u, some k) ∈ T.plan.jobs) :
    T.sharedRow D base c h = c (T.plan.cutId h 0) := by
  rw [sharedRow, ite_eq_left (show T.plan.RequestsCut h 0 from ⟨u, k, hk⟩)]

/-- Terminal folds keep the lower side throughout. The target flag says whether the
cut is horizontal, so it is the complement of the vertical flag of the shared cut. -/
def sharedPath (c : T.CutVector) (h : List Bool) (u : List ℕ) : List (Bool × ℝ) :=
  (List.range (T.plan.terminalLength u)).map fun j ↦
    let i := T.plan.cutId h (j + 1)
    (!T.plan.branchCuts.vertical i, c i)

/-- Reading all retained sides with the single vector agrees with reading the row targets
at the parent histories, then the terminal targets with the prefix retained throughout. -/
theorem shared_cutPath (c : T.CutVector) {h u} (hu : (h, u, none) ∈ T.plan.jobs) :
    (T.plan.cutPath h u).map (fun e ↦ (e.1, c e.2)) =
      (RowPlan.steps h).map (fun e ↦ (!e.1, T.sharedRow D base c e.2)) ++
        (T.sharedPath c h u).map (fun e ↦ (true, e.2)) := by
  simp only [SlabPlan.cutPath, SlabPlan.rowIds, sharedPath, List.map_append, List.map_map,
    Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨v, k, hk⟩ := ((SlabPlan.rowIds_spec hu).2 e he).1
  rw [T.sharedRow_split D base c hk]

theorem nominalCuts_row {h u k} (hk : (h, u, some k) ∈ T.plan.jobs) :
    T.nominalCuts D base p X (T.plan.cutId h 0) = (T.rows D base).seam h :=
  SlabPlan.cutValues_row _ _ hk

theorem nominalCuts_terminal {h u} (hu : (h, u, none) ∈ T.plan.jobs) {j : ℕ}
    (hj : j < (T.terminal D base p X h u).length) :
    T.nominalCuts D base p X (T.plan.cutId h (j + 1)) =
      (T.terminal D base p X h u)[j].2 := by
  have hl : j < T.plan.terminalLength u := hj.trans_eq (T.terminal_length ..)
  rw [nominalCuts, SlabPlan.cutValues_terminal _ _ hu hl, T.leafWord_eq hu,
    List.getElem?_eq_getElem hj]
  rfl

private theorem axis_of_append {xs : List (Bool × ℝ)} {ys : List ℝ} {d j : ℕ}
    (len : xs.length = d) (flags : ∀ e ∈ xs, e.1 = true)
    (hj : j < (xs ++ ys.map fun x ↦ (false, x)).length) :
    (!decide (d < j + 1)) = (xs ++ ys.map fun x ↦ (false, x))[j].1 := by
  by_cases hd : j < d
  · rw [List.getElem_append_left (hd.trans_eq len.symm), flags _ (List.getElem_mem _)]
    simp [Nat.not_lt.mpr (Nat.succ_le_of_lt hd)]
  rw [List.getElem_append_right (len.le.trans (le_of_not_gt hd)), List.getElem_map]
  simp [Nat.lt_succ_of_le (le_of_not_gt hd)]

theorem terminal_axis {h u} (hu : (h, u, none) ∈ T.plan.jobs) {j : ℕ}
    (hj : j < (T.terminal D base p X h u).length) :
    (!T.plan.branchCuts.vertical (T.plan.cutId h (j + 1))) =
      (T.terminal D base p X h u)[j].1 := by
  have hl : j < T.plan.terminalLength u := hj.trans_eq (T.terminal_length ..)
  rw [SlabPlan.branchCuts_vertical (show T.plan.RequestsCut h (j + 1) from ⟨u, hu, hl⟩)]
  obtain ⟨len, flags⟩ := D.endRows_spec ((T.rows D base).base h) T.plan.d ((T.rows D base).cells h)
  exact axis_of_append len flags hj

/-- The nominal vector recovers the exact list, including all the axes in order. -/
theorem sharedPath_nominal {h u} (hu : (h, u, none) ∈ T.plan.jobs) :
    T.sharedPath (T.nominalCuts D base p X) h u = T.terminal D base p X h u := by
  rw [sharedPath]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, terminal_length]
    rfl
  intro j _ hj
  rw [List.getElem_map, List.getElem_range]
  exact Prod.ext (T.terminal_axis D base p X hu hj) (T.nominalCuts_terminal D base p X hu hj)

/-- Read the shared coordinates as rounding targets, reserving the unused tolerance. -/
def readTargets (c : T.CutVector) (ε : ℝ)
    (hd : dist c (T.nominalCuts D base p X) + ε ≤ T.plan.menuTolerance T.plan.fixed.s) :
    T.Targets D base p X ε where
  row := T.sharedRow D base c
  path := T.sharedPath c
  rows_near := by
    intro z _
    rw [sharedRow]
    split
    next h =>
      obtain ⟨u, k, hk⟩ := h
      rw [← T.nominalCuts_row D base p X hk, ← Real.dist_eq]
      exact (add_le_add_left (dist_le_pi_dist _ _ _) ε).trans hd
    rw [sub_self, abs_zero]
    exact (add_le_add_left dist_nonneg ε).trans hd
  path_near := by
    intro h u hu
    rw [← T.sharedPath_nominal D base p X hu, sharedPath, sharedPath,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j _
    refine ⟨rfl, ?_⟩
    rw [← Real.dist_eq]
    exact (add_le_add_left (dist_le_pi_dist _ _ _) ε).trans hd

variable {J : Type*} [Finite J] (R : Finset Run) (A : Bool → Finset ℝ)
  (g : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card)

/-- Copy intercepts are separated within each leaf, even for reflection choices
that may eventually fail a side test. -/
def Separated (c : T.CutVector) (δ : ℝ) : Prop :=
  ∀ l : T.plan.CutLeaf, ∀ i j : T.plan.CutCopy l, i ≠ j →
    δ < |AxisHistory.time T.plan.branchCuts.vertical (T.plan.branchCuts.history l i) c (p i.1) -
      AxisHistory.time T.plan.branchCuts.vertical (T.plan.branchCuts.history l j) c (p j.1)|

private theorem guarded_near {R : Finset Run} {A : Bool → Finset ℝ} {c : T.CutVector}
    (hc : Guarded R A T.plan.branchCuts c) :
    ∀ᶠ z in 𝓝 (p, c), Guarded R A T.plan.branchCuts z.2 := by
  unfold Guarded
  refine eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ ?_
  let F := forbidden R A (T.plan.branchCuts.vertical i)
  have ho := F.finite_toSet.isClosed.isOpen_compl
  have h := (BranchCuts.continuous_project i (T.plan.branchCuts.ancestors l i)).comp
    (continuous_snd (X := ProbePair))
  exact (ho.preimage h).mem_nhds (hc l i)

/-- Perturb the actual menu within any given tolerance, preserving additional open
constraints. The same positive reserve controls subsequent movement of the probes
and *all* cuts, clearance from the extra guards, and the diagonal separations. -/
theorem exists_sharedTargets (ha : ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j))
    {U : Set (ProbePair × T.CutVector)} (ho : IsOpen U)
    (hu : (p, T.nominalCuts D base p X) ∈ U) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : T.CutVector, dist c (T.nominalCuts D base p X) < τ ∧
      ∃ ε > (0 : ℝ), ∃ target : T.Targets D base p X ε,
        target.row = T.sharedRow D base c ∧ target.path = T.sharedPath c ∧
        ∀ q d, dist q p ≤ ε → dist d c ≤ ε →
          (q, d) ∈ U ∧ Guarded R A T.plan.branchCuts d ∧
          (∀ j, ε < |(g j).gap (q, d)|) ∧ T.Separated q d ε := by
  have ht := T.plan.menuTolerance_pos T.plan.fixed.s
  obtain ⟨c, hd, hg, δ, hδ, hs⟩ := exists_guarded_perturbation R A T.plan.branchCuts
    (fun _ a t ↦ t a.1) (fun _ a ↦ continuous_apply a.1) g
    (SlabPlan.branchCuts_apart (p := T.plan) p ha) ho hu (lt_min hτ (half_pos ht))
  obtain ⟨hdτ, hdt⟩ := lt_min_iff.mp hd
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (T.guarded_near p hg))
  let ε := min (T.plan.menuTolerance T.plan.fixed.s / 2) (min δ (r / 2))
  have ht' : ε ≤ T.plan.menuTolerance T.plan.fixed.s / 2 := min_le_left ..
  have hδ' : ε ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hr' : ε < r := ((min_le_right ..).trans (min_le_right ..)).trans_lt (half_lt_self hr)
  have hε : 0 < ε := lt_min (half_pos ht) (lt_min hδ (half_pos hr))
  have hclose := (add_le_add hdt.le ht').trans_eq (add_halves _)
  refine ⟨c, hdτ, ε, hε, T.readTargets D base p X c ε hclose, rfl, rfl, ?_⟩
  intro q d hq hd
  have mem : (q, d) ∈ ball (p, c) r := by
    rw [mem_ball, Prod.dist_eq]
    exact (max_le hq hd).trans_lt hr'
  obtain ⟨⟨hU, hguards, hsep⟩, hwall⟩ := hb mem
  exact ⟨hU, hwall, fun j ↦ hδ'.trans_lt (hguards j),
    fun l i j hij ↦ hδ'.trans_lt (hsep l i j hij)⟩

end StatMech.Tiles.TorusStencil.Pattern
