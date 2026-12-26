module

public import StatMech.FK.Tiles.GridHistory
public import StatMech.FK.Tiles.LatticeMenu
public import StatMech.FK.Tiles.RowHistory

/-!
# Surviving histories of the selected marker grid

Pair the two chronological bit vectors at the same original marker. The row margin
comes from the initial cell, and a single column margin works for both schedules at
the given probe pair. This identifies the ideal copies before rounding or sorting.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Fold Diagram.BoxFrame Diagram.Seam

/-- Both coordinates start at the marker named by the same tag. Each incoming copy
passes its side test before the corresponding reflection bit acts. -/
@[ext]
structure MarkerHistory (p : ProbePair) (rows : List (Bool × ℝ)) (cuts : List ℝ) (δ γ : ℝ) where
  tag : Bool
  row : Fin rows.length → Bool
  column : Fin cuts.length → Bool
  row_ok : Survives (fun i ↦ RowHistory.keep δ (rows.get i))
    (fun i ↦ RowHistory.mirror (rows.get i)) row (p tag).2
  column_ok : ColumnSurvives column cuts.get (p tag).1 γ

namespace MarkerHistory

variable {p : ProbePair} {rows : List (Bool × ℝ)} {cuts : List ℝ} {δ γ : ℝ}

/-- The endpoint computed by the forward reflections on the two axes. -/
def center (h : MarkerHistory p rows cuts δ γ) : ℝ × ℝ :=
  (columnPos h.column cuts.get (p h.tag).1,
    applyMirrors h.row (fun i ↦ RowHistory.mirror (rows.get i)) (p h.tag).2)

theorem reaches (h : MarkerHistory p rows cuts δ γ) :
    RowHistory.Reaches δ rows.get (p h.tag).2 h.center.2 h.row :=
  ⟨h.row_ok, rfl⟩

/-- Applying the horizontal and then the vertical reflections to the original
probe gives the same endpoint as the two separate coordinate calculations. -/
theorem position (h : MarkerHistory p rows cuts δ γ) :
    AxisHistory.position (fun _ ↦ true) h.column cuts.get
      (AxisHistory.position (fun _ ↦ false) h.row (fun i ↦ (rows.get i).2) (p h.tag)) =
        h.center := by
  rw [h.reaches.position (p h.tag).1, position_vertical]
  rfl

private theorem entry {i : Bool} {t : ℝ}
    (hr : ∃! r, RowHistory.Reaches δ rows.get (p i).2 t r)
    (hc : ∀ c, ColumnSurvives c cuts.get (p i).1 γ)
    (hx : Function.Injective (abscissas (p i).1 cuts).get)
    (j : Fin (abscissas (p i).1 cuts).length) :
    ∃ h : MarkerHistory p rows cuts δ γ, h.tag = i ∧ h.column = columnEquiv (p i).1 cuts j ∧
      h.center = ((abscissas (p i).1 cuts).get j, t) ∧
      ∀ k : MarkerHistory p rows cuts δ γ, k.tag = i →
        k.center = ((abscissas (p i).1 cuts).get j, t) → k = h := by
  obtain ⟨r, h, uniq⟩ := hr
  refine ⟨⟨i, r, _, h.1, hc (columnEquiv (p i).1 cuts j)⟩, rfl, rfl,
    Prod.ext (columnEquiv_get _ _ _) h.2, ?_⟩
  rintro ⟨k, s, c, hs, _⟩ hk he
  change k = i at hk
  subst k
  obtain ⟨j', rfl⟩ := (columnEquiv (p i).1 cuts).surjective c
  have hs' := uniq s ⟨hs, congrArg Prod.snd he⟩
  have he' : columnPos (columnEquiv (p i).1 cuts j') cuts.get (p i).1 =
      (abscissas (p i).1 cuts).get j := congrArg Prod.fst he
  rw [columnEquiv_get] at he'
  have hj := hx he'
  subst s j'
  rfl

end MarkerHistory

namespace TorusStencil.Pattern

variable {lam c₀ : ℝ} (T : Pattern lam c₀)

/-- Chronological row cuts through the preliminary branch and the end folds. -/
def markerRows (D : CellChart ℕ) (base : ℝ) (q : List Bool) : List (Bool × ℝ) :=
  let R := T.rows D base
  R.rows q ++ D.endRows (R.base q) T.plan.d (R.cells q)

/-- Chronological column cuts on the selected branch. -/
def markerCuts (p : ProbePair) (X : ℝ) (u : List ℕ) : List ℝ :=
  (T.plan.schedule (T.winner u)).cuts (p (T.winner u)).1 X

/-- A single embedding of the full successful grid. Each copy is uniquely specified
by its original tag and ideal center, including the exact indexed column and the
height selected in its oriented cell. No separation of diagonal times is asserted. -/
structure GridHistories (D : CellChart ℕ) (base : ℝ) (a p : ProbePair) (X ε : ℝ)
    (solid : ℝ → ℝ → Prop) (q : List Bool) (u : List ℕ) (δ γ : ℝ) where
  height : ℕ → ℝ
  strict : StrictMonoOn height
    {r | Deep (if T.winner u then T.f else T.g) T.plan.k (outerFolds T.plan.d u) r}
  history : ↥(T.grid p X u) ↪ MarkerHistory p (T.markerRows D base q) (T.markerCuts p X u) δ γ
  tag : ∀ z, (history z).tag = z.val.2
  winner : ∀ z : ↥(T.grid p X u), z.val.2 = T.winner u
  column : ∀ z, (history z).column =
    columnEquiv (p (T.winner u)).1 (T.markerCuts p X u) z.val.1.2
  center : ∀ z, (history z).center =
    ((abscissas (p (T.winner u)).1 (T.markerCuts p X u)).get z.val.1.2, height z.val.1.1)
  unique : ∀ z h, h.tag = z.val.2 → h.center = (history z).center → h = history z
  cell : ∀ z : ↥(T.grid p X u), let R := T.rows D base
    let v := endCells T.plan.d (R.cells q)
    let l := D.seam (R.base q) v z.val.1.1
    height z.val.1.1 ∈ Set.Ioo l (l + (T.cells (T.winner u)).H)
  projects : ∀ z, (abscissaProjection (T.markerCuts p X u) (history z).center.1,
    axisProjection (T.markerRows D base q) (history z).center.2) = p z.val.2
  anchor : ∀ z, axisProjection (T.markerRows D base q)
    ((history z).center.2 + (T.cells (T.winner u)).H) = (a (T.winner u)).2
  slab : ∀ z, ProtectedSlab (T.markerCuts p X u) (T.markerRows D base q)
    (history z).center.1 (history z).center.2 (T.plan.schedule (T.winner u)).δ ε solid

/-- A positive column margin shared by all branches, chosen before the menu path. -/
theorem markerMargin (p : ProbePair) (X : ℝ) :
    ∃ γ > 0, ∀ i, let cuts := (T.plan.schedule i).cuts (p i).1 X
      ∀ r, ColumnSurvives r cuts.get (p i).1 γ := by
  have each (i : Bool) : ∃ γ > 0, let cuts := (T.plan.schedule i).cuts (p i).1 X
      ∀ r, ColumnSurvives r cuts.get (p i).1 γ := by
    obtain ⟨_, hc, _⟩ := (T.plan.schedule i).tail (p i).1 X
    exact hc.columnMargins
  obtain ⟨u, hu, h⟩ := each true
  obtain ⟨v, hv, k⟩ := each false
  refine ⟨min u v, lt_min hu hv, ?_⟩
  intro i cuts r
  cases i
  · exact (k r).perturb (ε := 0) (by simp [cuts]) (by simp)
  exact (h r).perturb (ε := 0) (by simp [cuts]) (by simp)

namespace GridHistories

variable {T : Pattern lam c₀} {D : CellChart ℕ} {base X ε δ γ : ℝ}
  {a p : ProbePair} {solid : ℝ → ℝ → Prop} {q : List Bool} {u : List ℕ}
  (H : T.GridHistories D base a p X ε solid q u δ γ)

/-- Even after forgetting the tag, the two bit vectors recover the grid entry. -/
theorem bits_injective :
    Function.Injective (fun z ↦ ((H.history z).row, (H.history z).column)) := by
  intro z w h
  apply H.history.injective
  exact MarkerHistory.ext (by rw [H.tag, H.tag, H.winner, H.winner])
    (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem center_injective : Function.Injective (fun z ↦ (H.history z).center) := by
  intro z w h
  exact H.history.injective (H.unique w _ (by rw [H.tag, H.winner, H.winner]) h)

/-- Invert a tag-preserving embedding of the grid on its exact image, as required
by `Readout.matched` and `Readout.kind`. The codomain may consist of the ideal
histories themselves or copies obtained by transporting the same bits. -/
theorem matched {β : Type*} (e : ↥(T.grid p X u) ↪ β) (tag : β → Bool)
    (ht : ∀ z, tag (e z) = (H.history z).tag) :
    let selected := (T.grid p X u).attach.map e
    let xs := abscissas (p (T.winner u)).1 (T.markerCuts p X u)
    ∃ index : β → (ℕ × Fin xs.length) × Bool, (∀ z, index (e z) = z.val) ∧
      Set.BijOn index ↑selected (SetLike.coe (T.grid p X u)) ∧
      ∀ h ∈ selected, (index h).2 = tag h := by
  intro selected xs
  let fallback : β → (ℕ × Fin xs.length) × Bool :=
    fun h ↦ ((0, ⟨0, by unfold xs; rw [length_abscissas]; positivity⟩), tag h)
  let index := Function.extend e Subtype.val fallback
  have inv (z) : index (e z) = z.val := e.injective.extend_apply _ _ z
  refine ⟨index, inv, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
    rw [inv]
    exact z.property
  · intro x hx y hy he
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy
    rw [inv, inv] at he
    exact congrArg e (Subtype.ext he)
  · intro z hz
    let w : ↥(T.grid p X u) := ⟨z, hz⟩
    exact ⟨e w, Finset.mem_map_of_mem _ (Finset.mem_attach _ _), inv w⟩
  intro y hy
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
  rw [inv, ht, H.tag]

end GridHistories
end TorusStencil.Pattern

open TorusStencil

namespace MarkerChart.Window.Fits

variable {lam c₀ : ℝ} {T : Pattern lam c₀} {K : Set ProbePair} {levels walls : Finset ℝ}
  {X G B g : ℝ} {P : ProbeBands K levels walls X G} {W : MarkerChart.Window P}
  {hB : 0 ≤ B} {hg : 0 < g} {D : CellChart ℕ} {a p : ProbePair}

/-- At a fitted probe pair one positive column margin and the original row margin
work for every terminal grid. The selected copies inherit the protected slabs at
the very same centers, with no new residue or proximity tests. -/
theorem markerHistories (fit : W.Fits hB hg a p T D) :
    ∃ γ > 0, ∀ {q u ε solid}, T.plan.TerminalSlabs D (-W.R) a p X ε solid q u →
      Nonempty (T.GridHistories D (-W.R) a p X ε solid q u (P.H / 4) γ) := by
  obtain ⟨γ, hγ, hc⟩ := T.markerMargin p X
  refine ⟨γ, hγ, ?_⟩
  intro q u ε solid slab
  let i := T.winner u
  let R := T.rows D (-W.R)
  let rows := T.markerRows D (-W.R) q
  let cuts := T.markerCuts p X u
  let xs := abscissas (p i).1 cuts
  let G := ↥(T.grid p X u)
  let H := MarkerHistory p rows cuts (P.H / 4) γ
  have inv := R.rowInventory fit.partition (fit.mem i) (div_nonneg P.pos.le (by norm_num))
    (fit.interior i).1 q T.plan.d
  obtain ⟨_, _, _, _, hx, b, hm, hb⟩ := slab
  have tag (z : G) : z.val.2 = i := (hb _ _ _ z.property).1
  have deep (z : G) : Deep (if i then T.f else T.g) T.plan.k (outerFolds T.plan.d u)
      z.val.1.1 := by
    rw [← tag z]
    exact (mem_candidateGrid.mp z.property).2.1
  have entry (z : G) : ∃ h : H, h.tag = i ∧ h.column = columnEquiv (p i).1 cuts z.val.1.2 ∧
      h.center = (xs.get z.val.1.2, b z.val.1.1) ∧
      ∀ k : H, k.tag = i → k.center = (xs.get z.val.1.2, b z.val.1.1) → k = h :=
    MarkerHistory.entry (p := p) (i := i) (inv.preimage (hb _ _ _ z.property).2.2.2.1)
      (hc i) hx z.val.1.2
  let e := fun z ↦ (entry z).choose
  have he (z : G) := (entry z).choose_spec
  have inj : Function.Injective e := by
    intro z w eq
    have pos := (he z).2.2.1.symm.trans ((congrArg MarkerHistory.center eq).trans (he w).2.2.1)
    have col := (he z).2.1.symm.trans ((congrArg MarkerHistory.column eq).trans (he w).2.1)
    exact Subtype.ext (Prod.ext (Prod.ext (hm.injOn (deep z) (deep w) (congrArg Prod.snd pos))
      ((columnEquiv _ _).injective col)) ((tag z).trans (tag w).symm))
  have center (z : G) : (e z).center = (xs.get z.val.1.2, b z.val.1.1) := (he z).2.2.1
  refine ⟨⟨b, hm, ⟨e, inj⟩, fun z ↦ (he z).1.trans (tag z).symm, tag, fun z ↦ (he z).2.1,
    center, ?_, fun z ↦ (hb _ _ _ z.property).2.1, ?_, ?_, ?_⟩⟩
  · intro z h ht hp
    exact (he z).2.2.2 h (ht.trans (tag z)) (hp.trans (he z).2.2.1)
  · intro z
    rw [Function.Embedding.coeFn_mk, center, tag z]
    exact Prod.ext (hb _ _ _ z.property).2.2.1 (hb _ _ _ z.property).2.2.2.1
  · intro z
    rw [Function.Embedding.coeFn_mk, center]
    exact (hb _ _ _ z.property).2.2.2.2.2.1
  intro z
  rw [Function.Embedding.coeFn_mk, center]
  exact (hb _ _ _ z.property).2.2.2.2.2.2

/-- Every terminal job of the fixed menu admits these histories at the menu's
common slab tolerance, using only the support and remaining-solid tests. -/
theorem menuHistories (fit : W.Fits hB hg a p T D) :
    ∃ γ > 0, ∀ {L : ℝ}, (∀ i, (p i).1 - B ≤ L) → ∀ {solid : ℝ → ℝ → Prop},
      (∀ x z, solid x z → L ≤ x ∧ P.Remaining g x z) →
      ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
        Nonempty (T.GridHistories D (-W.R) a p X (T.plan.menuTolerance T.plan.fixed.s)
          solid q u (P.H / 4) γ) := by
  obtain ⟨γ, hγ, grid⟩ := fit.markerHistories
  have menu := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at menu
  have paths := fit.partition.menu_paths menu
  refine ⟨γ, hγ, ?_⟩
  intro L hl solid hs q u hq
  exact grid (T.plan.terminalSlabs fit.cells paths fit.anchor fit.near fit.label fit.low
    fit.height hl hs hq)

end MarkerChart.Window.Fits
end StatMech.Tiles
