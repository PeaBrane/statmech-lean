module

public import StatMech.FK.Tiles.CompactTargets
public import StatMech.FK.Tiles.MarkerHistories
import Mathlib.Tactic.Positivity

/-!
# Freezing the nominal marker schedules

The column margin is obtained at a single probe pair. Choose a tolerance for the full
depth of that menu before perturbing its cuts. Compactness then gives finitely many such
menus and a common reserve for moving the probes, with no continuity assumption on the
schedules. The original nominal pair still indexes all the histories after a move.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.MarkerChart.Window

open Filter Fold Metric Real SecondaryGaps Topology TorusStencil

variable {lam c₀ X G B g : ℝ} {K : Set ProbePair} {heights walls : Finset ℝ}
  {P : ProbeBands K heights walls X G} (W : Window P) (hB : 0 ≤ B) (hg : 0 < g)
  {J : Type*} (R : Finset Run) (A : Bool → Finset ℝ)

/-- One nominal chart, with a single vector of perturbed cuts. The depth tests include
the end folds. Both margins refer to histories at the fixed nominal probe `p`. -/
structure FrozenMenu (T : Pattern lam c₀)
    (guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card)
    (U : Set (ProbePair × T.CutVector)) where
  p : ProbePair
  mem : p ∈ K
  anchor : ProbePair
  D : CellChart ℕ
  fit : W.Fits hB hg anchor p T D
  γ : ℝ
  column_pos : 0 < γ
  histories : ∀ {q u e solid}, T.plan.TerminalSlabs D (-W.R) anchor p X e solid q u →
    Nonempty (T.GridHistories D (-W.R) anchor p X e solid q u (P.H / 4) γ)
  τ : ℝ
  depth : ∀ z ∈ T.plan.jobs,
    (1 + 2 * ((T.markerRows D (-W.R) z.1).length : ℝ)) * τ ≤ P.H / 4 ∧
    (1 + 2 * ((T.markerCuts p X z.2.1).length : ℝ)) * τ ≤ γ
  v : T.CutVector
  ε : ℝ
  pos : 0 < ε
  patch : T.TargetPatch R A guards U τ (p, T.nominalCuts D (-W.R) p X) v ε

section
variable {W hB hg R A} {T : Pattern lam c₀}
  {guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card}
  {U : Set (ProbePair × T.CutVector)} (m : W.FrozenMenu hB hg R A T guards U)

theorem FrozenMenu.lt_tolerance : m.ε < m.τ :=
  (le_add_of_nonneg_left dist_nonneg).trans_lt (lt_min_iff.mp m.patch.near).1

theorem FrozenMenu.guarded : Guarded R A T.plan.branchCuts m.v :=
  (m.patch.stable m.p m.v ((dist_self _).trans_le m.pos.le)
    ((dist_self _).trans_le m.pos.le)).2.1

/-- The rows of this chart realize the fixed schedule throughout the patch. -/
theorem FrozenMenu.paths : (T.rows m.D (-W.R)).Realizes T.plan.fixed.s := by
  have menu := T.plan.fixed.menu
  rw [T.plan.fixed_spec.2] at menu
  exact m.fit.partition.menu_paths menu

/-- The same column margin works at every terminal job for any admissible solid. -/
theorem FrozenMenu.grid {L : ℝ} (hl : ∀ i, (m.p i).1 - B ≤ L) {solid : ℝ → ℝ → Prop}
    (hs : ∀ x y, solid x y → L ≤ x ∧ P.Remaining g x y)
    {q u} (job : (q, u, none) ∈ T.plan.jobs) :
    Nonempty (T.GridHistories m.D (-W.R) m.anchor m.p X (T.plan.menuTolerance T.plan.fixed.s)
      solid q u (P.H / 4) m.γ) :=
  m.histories (T.plan.terminalSlabs m.fit.cells m.paths m.fit.anchor m.fit.near m.fit.label
    m.fit.low m.fit.height hl hs job)

private theorem small_error (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 + 2 * (n : ℝ)) * t ≤ δ := by
  have hn : (0 : ℝ) < 1 + 2 * n := by positivity
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ / (1 + 2 * n) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd hn))
  exact h.mono fun _ ht ↦ (mul_comm ..).trans_le ((lt_div_iff₀ hn).mp ht).le

private theorem freeze [Finite J] {p a : ProbePair} {D : CellChart ℕ}
    (fit : W.Fits hB hg a p T D) (hp : p ∈ K)
    (ha : ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j))
    (ho : IsOpen U) (hu : (p, T.nominalCuts D (-W.R) p X) ∈ U) :
    ∃ m : W.FrozenMenu hB hg R A T guards U, m.p = p ∧ m.anchor = a := by
  obtain ⟨γ, hγ, hist⟩ := fit.markerHistories
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ T.plan.jobs,
      (1 + 2 * ((T.markerRows D (-W.R) z.1).length : ℝ)) * t ≤ P.H / 4 ∧
      (1 + 2 * ((T.markerCuts p X z.2.1).length : ℝ)) * t ≤ γ :=
    (List.finite_toSet T.plan.jobs).eventually_all.mpr fun _ _ ↦
      (small_error _ (div_pos P.pos (by norm_num))).and (small_error _ hγ)
  obtain ⟨τ, hτ, depth⟩ := (eventually_mem_nhdsWithin.and small).exists
  let z := (p, T.nominalCuts D (-W.R) p X)
  obtain ⟨M⟩ := T.exists_targetAtlas R A guards (τ := τ) (U := U)
    (isCompact_singleton (x := z)) (by rintro _ rfl; exact ha) ho (by
      rintro _ rfl
      exact ⟨D, -W.R, X, hu, (dist_self _).trans_lt
        (lt_min hτ (T.plan.menuTolerance_pos T.plan.fixed.s))⟩)
  obtain ⟨v, _, hv⟩ := M.cover z (Set.mem_singleton z)
  exact ⟨⟨p, hp, a, D, fit, γ, hγ, hist, τ, depth, v, M.reserve, M.pos,
    hv z ((dist_self _).trans_le M.pos.le)⟩, rfl, rfl⟩

end

/-- A finite choice of charts for the two orders. A point of the compact set chooses
its chart before the actual probe moves within `reserve`. The patch radii can differ. -/
structure FrozenAtlas (T : Bool → Pattern lam c₀)
    (guards : ∀ o, J → BranchCuts.Guard ProbePair (T o).plan.cutKeys.card)
    (U : ∀ o, Set (ProbePair × (T o).CutVector)) where
  menus : Finset (Σ o, W.FrozenMenu hB hg R A (T o) (guards o) (U o))
  ordered : ∀ m ∈ menus, m.1 = order m.2.anchor
  reserve : ℝ
  pos : 0 < reserve
  bound : ∀ m ∈ menus, reserve ≤ m.2.ε
  cover : ∀ z ∈ K, ∃ m ∈ menus, dist z m.2.p + reserve ≤ m.2.ε

/-- Choose the charts, histories, margins and guarded vectors simultaneously. Open
constraints need only hold for the initial nominal menus. One can take `U o = Set.univ`. -/
theorem exists_frozenAtlas [Finite J] (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀)
    (guards : ∀ o, J → BranchCuts.Guard ProbePair (atlas P hB hg hρ hc₀ o).plan.cutKeys.card)
    (U : ∀ o, Set (ProbePair × (atlas P hB hg hρ hc₀ o).CutVector))
    (hK : IsCompact K) (ha : ∀ p ∈ K, ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j))
    (ho : ∀ o, IsOpen (U o))
    (hu : ∀ p ∈ K, ∀ a D, let T := atlas P hB hg hρ hc₀ (order a)
      W.Fits hB hg a p T D → (p, T.nominalCuts D (-W.R) p X) ∈ U (order a)) :
    Nonempty (W.FrozenAtlas hB hg R A (atlas P hB hg hρ hc₀) guards U) := by
  classical
  let T := atlas P hB hg hρ hc₀
  let Entry := Σ o, W.FrozenMenu hB hg R A (T o) (guards o) (U o)
  have localMenu (z : K) : ∃ m : Entry, m.2.p = z.val ∧ m.1 = order m.2.anchor := by
    obtain ⟨a, _, h⟩ := W.cover hB hg hρ hc₀ z.property
    obtain ⟨D, fit⟩ := h z.val ((dist_self _).trans_le (div_nonneg P.pos.le (by norm_num)))
    obtain ⟨m, hp, he⟩ := freeze (R := R) (A := A) (guards := guards (order a)) fit
      z.property (ha _ z.property) (ho _) (hu _ z.property a D fit)
    exact ⟨⟨order a, m⟩, hp, congrArg order he.symm⟩
  choose m hm he using localMenu
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun z hz ↦ ball z ((m ⟨z, hz⟩).2.ε / 2))
    (fun _ _ ↦ ball_mem_nhds _ (half_pos (m _).2.pos))
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ F, r < (m z).2.ε / 2 :=
    F.eventually_all.mpr fun z _ ↦
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (m z).2.pos))
  obtain ⟨r, hr, h⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨⟨F.image m, ?_, r, hr, ?_, ?_⟩⟩
  · intro e hmem
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hmem
    exact he z
  · intro e hmem
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
    exact (h z hz).le.trans (half_le_self (m z).2.pos.le)
  intro z hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hF hz)
  refine ⟨m x, Finset.mem_image_of_mem m hx, ?_⟩
  rw [hm x]
  exact (add_le_add (mem_ball.mp hzx).le (h x hx).le).trans_eq (add_halves _)

/-- No supplementary open constraints or guards are needed for the wall and copy tests. -/
theorem exists_wallAtlas (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀)
    (hK : IsCompact K) (ha : ∀ p ∈ K, ∀ i j, i ≠ j → AxisHistory.Apart (p i) (p j)) :
    Nonempty (W.FrozenAtlas hB hg R A (atlas P hB hg hρ hc₀)
      (fun _ ↦ Fin.elim0) (fun _ ↦ Set.univ)) :=
  W.exists_frozenAtlas hB hg R A hρ hc₀ _ _ hK ha (fun _ ↦ isOpen_univ)
    (fun _ _ _ _ _ ↦ Set.mem_univ _)

namespace FrozenAtlas

variable {W hB hg R A} {T : Bool → Pattern lam c₀}
  {guards : ∀ o, J → BranchCuts.Guard ProbePair (T o).plan.cutKeys.card}
  {U : ∀ o, Set (ProbePair × (T o).CutVector)}
  (M : W.FrozenAtlas hB hg R A T guards U)

/-- The same entry covers every allowed displacement of the physical probe pair. -/
theorem moving {z : ProbePair} (hz : z ∈ K) :
    ∃ m ∈ M.menus, ∀ q, dist q z ≤ M.reserve → dist q m.2.p ≤ m.2.ε := by
  obtain ⟨m, hm, h⟩ := M.cover z hz
  refine ⟨m, hm, fun q hq ↦ (dist_triangle q z m.2.p).trans ?_⟩
  exact (add_comm ..).trans_le ((add_le_add le_rfl hq).trans h)

/-- Project the cuts of all menus, of either order, before opening any secondary gaps. -/
def levels : Bool → Finset ℝ := by
  classical
  exact SecondaryGaps.levels (fun o ↦ (T o).plan.branchCuts)
    (M.menus.image fun m ↦ ⟨m.1, m.2.v⟩)

/-- For all sufficiently small secondary radii the frozen choices are unchanged.
The common rounding allowance can decrease with the radius. -/
theorem exists_gaps :
    ∃ σ₀ > 0, ∀ σ, 0 < σ → σ ≤ σ₀ → Margins R A M.levels σ ∧
      ∃ ε > 0, ε ≤ M.reserve ∧ ∀ m ∈ M.menus,
        Vacant R A M.levels σ ε (T m.1).plan.branchCuts m.2.v := by
  classical
  let v : (Σ o, W.FrozenMenu hB hg R A (T o) (guards o) (U o)) →
      CutTemplate (fun o ↦ (T o).plan.cutKeys.card) := fun m ↦ ⟨m.1, m.2.v⟩
  have hv : ∀ a ∈ M.menus.image v, Guarded R A (T a.history).plan.branchCuts a.cuts := by
    intro a ha
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
    exact m.2.guarded
  obtain ⟨σ₀, h₀, hs⟩ := exists_uniform_gaps (P := fun o ↦ (T o).plan.branchCuts) hv
  refine ⟨σ₀, h₀, fun σ hσ hle ↦ ?_⟩
  obtain ⟨hm, ε, hε, h⟩ := hs σ hσ hle
  refine ⟨hm, min ε M.reserve, lt_min hε M.pos, min_le_right .., ?_⟩
  intro m hmem d hd l i s hi p hp
  have he := min_le_left ε M.reserve
  exact he.trans_lt (h _ (Finset.mem_image_of_mem v hmem) d (hd.trans he) l i s (hi.trans he) p hp)

end FrozenAtlas
end StatMech.Tiles.MarkerChart.Window
