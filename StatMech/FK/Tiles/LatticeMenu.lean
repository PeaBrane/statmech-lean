module

public import StatMech.FK.Tiles.RoundPath
public import StatMech.FK.Tiles.GridReadout
public import StatMech.FK.Tiles.MarkerChart
public import StatMech.FK.Tiles.MenuSlabs
public import StatMech.FK.Tiles.RouteRuns

/-!
# A single rounded lattice menu for the labeled stencil

The real atlas specifies every row, the selected marker, the end cuts, and the
abscissa schedule. At an interior request the same integer cut is used for both
children. The terminal list is read in diagonal order on the surviving box
histories. The inputs still include margins under perturbation, the geometric
grid match, and interpretation of the discarded and retained states.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Diagram BoxFrame Inventory

variable {M : ℕ} [NeZero M] {lam c₀ : ℝ} (T : Pattern lam c₀)

/-- The actual preliminary menu at the fixed design depth. -/
def rows (D : CellChart ℕ) (base : ℝ) : RowPlan ℕ := ⟨D, base, T.word, T.plan.jobs⟩

/-- The empty class uses the low schedule, with no selected copies. -/
def winner (u : List ℕ) := (selectedMarker T.f T.g u).getD false

/-- All end folds followed by all abscissa folds, each retaining the prefix. -/
def terminal (D : CellChart ℕ) (base : ℝ) (p : ProbePair) (X : ℝ)
    (h : List Bool) (u : List ℕ) : List (Bool × ℝ) :=
  let R := T.rows D base
  let i := T.winner u
  D.endRows (R.base h) T.plan.d (R.cells h) ++
    ((T.plan.schedule i).cuts (p i).1 X).map (fun x ↦ (false, x))

theorem terminal_length (D : CellChart ℕ) (base : ℝ) (p : ProbePair) (X : ℝ)
    (h : List Bool) (u : List ℕ) :
    (T.terminal D base p X h u).length = T.plan.d + (T.plan.schedule (T.winner u)).n := by
  simp only [terminal, List.length_append, List.length_map, (D.endRows_spec _ _ _).1,
    SlabSchedule.length]

/-- The marker grid on that very word, with the actual abscissa of its selected probe. -/
def grid (p : ProbePair) (X : ℝ) (u : List ℕ) :=
  let i := T.winner u
  candidateGrid T.f T.g (X - (T.cells i).H) (T.cells i).H (T.cells i).width (p i).1
    ((T.plan.schedule i).cuts (p i).1 X) T.plan.k T.plan.d u

/-- Maximum depth before median extraction. -/
def axisDepth : ℕ := T.plan.fixed.s + T.plan.stageBound

/-- A common upper bound for the number of obstructed lines on either axis. -/
def obstruction (F : ℕ) := 2 ^ T.axisDepth * F

/-- A simultaneous real perturbation, before any rounding. The row target is
indexed by history, so the two children cannot perturb a shared seam differently.
The reserve `ε` is for rounding, after separating the diagonal coordinates. -/
structure Targets (D : CellChart ℕ) (base : ℝ) (p : ProbePair) (X ε : ℝ) where
  row : List Bool → ℝ
  path : List Bool → List ℕ → List (Bool × ℝ)
  rows_near : ∀ z ∈ T.plan.jobs, |row z.1 - (T.rows D base).seam z.1| + ε ≤
    T.plan.menuTolerance T.plan.fixed.s
  path_near : ∀ {h u}, (h, u, none) ∈ T.plan.jobs →
    List.Forall₂ (fun x y ↦ x.1 = y.1 ∧ |x.2 - y.2| + ε ≤ T.plan.menuTolerance T.plan.fixed.s)
      (path h u) (T.terminal D base p X h u)

private theorem total_error {x y z ε δ : ℝ} (hx : |x - y| ≤ ε) (hy : |y - z| + ε ≤ δ) :
    |x - z| ≤ δ := by
  linarith only [abs_sub_le x y z, hx, hy]

omit [NeZero M] in
private theorem follows_trans {n : ℕ} {ε δ : ℝ} {xs ys : List (Bool × ℝ)}
    {cs : List (BoxFrame.Seam M × Bool)}
    (h : List.Forall₂ (fun x y ↦ x.1 = y.1 ∧ |x.2 - y.2| + ε ≤ δ) xs ys)
    (f : Follows n ε xs cs) : Follows n δ ys cs := by
  induction h generalizing cs with
  | nil =>
    cases f
    exact .nil
  | cons e _ ih =>
    cases f with
    | cons he ft =>
      obtain ⟨c, hc, rfl⟩ := he
      exact .cons ⟨c, total_error hc e.2, by rw [e.1]⟩ (ih ft)

/-- Geometric tests on small perturbations of the prescribed real cuts. No
particular rounding, ordered inventory, tally, or assumed cost bound is required. -/
structure Robust (root : BoxFrame M) (tag : root.ι → Bool) (r B n : ℕ)
    (gap ε : ℝ) (realizes : ℕ → Comb M → Projected → Prop)
    (D : CellChart ℕ) (base : ℝ) (a p : ProbePair) (X : ℝ) (solid : ℝ → ℝ → Prop)
    (target : T.Targets D base p X ε) : Prop where
  rows_clear : ∀ c, CloseRows (T.rows D base) target.row n ε c → ∀ {h u j},
    (h, u, some j) ∈ T.plan.jobs →
      (root.node (rowSeams M c) h).Clearance r B true (c h)
  ends : ∀ c, CloseRows (T.rows D base) target.row n ε c →
    CloseRows (T.rows D base) (T.rows D base).seam n (T.plan.menuTolerance T.plan.fixed.s) c →
    (∀ {h u j}, (h, u, some j) ∈ T.plan.jobs →
      (root.node (rowSeams M c) h).Clear r (rowSeams M c h)) →
    ∀ {h u}, (h, u, none) ∈ T.plan.jobs →
    T.plan.TerminalSlabs D base a p X (T.plan.menuTolerance T.plan.fixed.s) solid h u →
    let q := root.node (rowSeams M c) h
    let empty := fun N ↦ Projected.live realizes gap T.plan.fixed.d N []
    let xs := target.path h u
    Margins r B n ε empty (fun _ ↦ True) q xs ∧
      ∀ cs, Follows n ε xs cs →
        Follows n (T.plan.menuTolerance T.plan.fixed.s) (T.terminal D base p X h u) cs → q.Free r empty cs →
        Nonempty (root.Readout tag (branchCuts (rowSeams M c) h ++ cs)
          (q.follow cs) n T.plan.fixed.d gap realizes (T.grid p X u))

variable {T} {K : Set ProbePair} {levels walls : Finset ℝ} {X G L U g : ℝ}
  {P : ProbeBands K levels walls X G} {W : MarkerChart.Window P}
  {hU : 0 ≤ U} {hg : 0 < g} {D : CellChart ℕ} {a p : ProbePair}
  {solid : ℝ → ℝ → Prop} {r B n F : ℕ} {gap ε : ℝ}
  {root : BoxFrame M} {tag : root.ι → Bool} {realizes : ℕ → Comb M → Projected → Prop}

/-- The row menu and every following retained path can be rounded on the same
torus. The output is exactly the placement used by `ProjectedData.rules`. -/
theorem Robust.place {target : T.Targets D (-W.R) p X ε}
    (h : T.Robust root tag r B n gap ε realizes D (-W.R) a p X solid target)
    (fit : W.Fits hU hg a p T D) (hl : ∀ i, (p i).1 - U ≤ L)
    (hs : ∀ x z, solid x z → L ≤ x ∧ P.Remaining g x z)
    (he : Even M) (hn : 0 < n) (hf : ∀ b, (root.terms.stringLines b).card ≤ F)
    (hM : T.obstruction F < M / 2) (mesh : (T.obstruction F : ℝ) + 1 ≤ ε * n) :
    Nonempty (T.plan.Placed r root.terms (Projected.live realizes gap)) := by
  have menu := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at menu
  have ht : (T.rows D (-W.R)).Realizes T.plan.fixed.s := fit.partition.menu_paths menu
  have le : 2 ^ T.plan.fixed.s * F ≤ T.obstruction F :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  obtain ⟨c, close, clear⟩ := round_menu ht he hn hf (le.trans_lt hM)
    ((add_le_add_left (Nat.cast_le.mpr le) 1).trans mesh) h.rows_clear
  refine ⟨⟨fit.once true, fit.once false, fit.disjoint, root, rfl, rowSeams M c, clear, ?_⟩⟩
  intro q u hq
  have slab := T.plan.terminalSlabs fit.cells ht fit.anchor fit.near fit.label fit.low fit.height
    hl hs hq
  have near : CloseRows (T.rows D (-W.R)) (T.rows D (-W.R)).seam n
      (T.plan.menuTolerance T.plan.fixed.s) c :=
    fun z hz ↦ total_error (close z hz) (target.rows_near z hz)
  obtain ⟨margins, finish⟩ := h.ends c close near clear hq slab
  let xs := target.path q u
  have hq' : q.length ≤ T.plan.fixed.s := by
    have h' := ht.depth (q, u, none) hq
    simpa using h'
  have hxs : xs.length ≤ T.plan.stageBound := by
    unfold xs
    rw [(target.path_near hq).length_eq, terminal_length]
    unfold SlabPlan.stageBound
    apply Nat.add_le_add_left
    cases T.winner u
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hsize : 2 ^ xs.length * (2 ^ q.length * F) ≤ T.obstruction F := by
    rw [← mul_assoc, ← pow_add, add_comm xs.length]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hq' hxs))
  have line (b : Bool) :
      ((root.node (rowSeams M c) q).terms.stringLines b).card ≤ 2 ^ q.length * F :=
    (root.card_stringLines_node _ _ _).trans (Nat.mul_le_mul_left _ (hf b))
  obtain ⟨cs, follows, free, _⟩ := round_path he hn line (hsize.trans_lt hM)
    ((add_le_add_left (Nat.cast_le.mpr hsize) 1).trans mesh) margins
  have along := follows_trans (target.path_near hq) follows
  obtain ⟨read⟩ := finish cs follows along free
  obtain ⟨tags, labels, live⟩ := read.start
  exact ⟨T.winner u, (p (T.winner u)).1, X, tags, cs, labels,
    along.length_eq.symm.trans (T.terminal_length ..), free, live⟩

end StatMech.Tiles.TorusStencil.Pattern
