module

public import StatMech.FK.Tiles.ChartLifts
public import StatMech.FK.Tiles.FrozenMenus
public import StatMech.FK.Tiles.LatticeRoot
public import StatMech.FK.Tiles.PhysicalRows

/-!
# Using the finite atlas on the actual stencil

The nominal probe and all the cut positions are fixed by a menu. After
choosing the mesh, a large enough period accommodates every integer chart
on the menu. Only the two center lifts need to be supplied for the initial
frame. Clearance, admissibility of discarded branches and realization of
the final exterior states remain geometric and analytic inputs.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.MarkerChart.Window
open Filter Fold TorusStencil Diagram Diagram.BoxFrame Diagram.Seam Diagram.Inventory

variable {lam c₀ X G B g σ : ℝ} {K : Set ProbePair} {levels walls : Finset ℝ}
  {P : ProbeBands K levels walls X G} {W : Window P} {hB : 0 ≤ B} {hg : 0 < g}
  {J : Type*} {R : Finset SecondaryGaps.Run} {A : Bool → Finset ℝ}
  {T : Pattern lam c₀} {guards : J → BranchCuts.Guard ProbePair T.plan.cutKeys.card}
  {U : Set (ProbePair × T.CutVector)} (m : W.FrozenMenu hB hg R A T guards U)
  {n M r b L : ℕ}

namespace FrozenMenu

/-- One integer chart covers every path and every representative considered
in the two comparisons, nominal and shifted. -/
def Room (n L M r : ℕ) (gap : ℝ) : Prop :=
  ∃ k : ℕ, 2 * k < M ∧ ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
    T.BranchRoom m.D (-W.R) m.p X q u m.v n L k M r m.τ (P.H / 4) m.γ m.ε gap

private theorem eventually_size {α : Type*} (hn : 0 < n) (xs : List α) (a : α → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ xs, a x ≤ (n : ℝ)⁻¹ * k := by
  classical
  simp_rw [← List.mem_toFinset]
  refine xs.toFinset.eventually_all.mpr fun x _ ↦ ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((n : ℝ) * a x))] with k hk
  rwa [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < n)]

/-- The threshold for the period is taken after fixing the mesh. -/
theorem eventually_room (hn : 0 < n) (L r : ℕ) (gap : ℝ) :
    ∀ᶠ M in atTop, m.Room n L M r gap := by
  classical
  have bound : ∀ᶠ k : ℕ in atTop, ∀ z ∈ T.plan.jobs.toFinset,
      (∀ x ∈ T.markerRows m.D (-W.R) z.1, |x.2| + m.τ ≤ (n : ℝ)⁻¹ * k) ∧
      (∀ x ∈ T.markerCuts m.p X z.2.1, |x| + m.τ ≤ (n : ℝ)⁻¹ * k) ∧
      (∀ x ∈ T.shifted m.D (-W.R) m.v z.1 z.2.1, |x| + m.ε ≤ (n : ℝ)⁻¹ * k) :=
    T.plan.jobs.toFinset.eventually_all.mpr fun z _ ↦ (eventually_size hn _ _).and
      ((eventually_size hn _ _).and (eventually_size hn _ _))
  obtain ⟨k, hk⟩ := bound.exists
  let d := fun z : Fold.Request ℕ ↦
    (T.markerRows m.D (-W.R) z.1).length + (T.markerCuts m.p X z.2.1).length
  have room : ∀ᶠ M : ℕ in atTop, ∀ z ∈ T.plan.jobs.toFinset,
      L + d z * (2 * k + 1) < M / 8 := by
    refine T.plan.jobs.toFinset.eventually_all.mpr fun z _ ↦ ?_
    filter_upwards [eventually_ge_atTop (8 * (L + d z * (2 * k + 1) + 1))] with M hM
    omega
  have bands : ∀ᶠ M : ℕ in atTop, ∀ z ∈ T.plan.jobs.toFinset,
      BoxFrame.rowThreshold r (Projected.bandRows n gap).natAbs T.plan.fixed.d
        (2 * (L + d z * (2 * k + 1))) < M :=
    T.plan.jobs.toFinset.eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
  filter_upwards [room, bands, eventually_gt_atTop (2 * k)] with M hM hb h
  refine ⟨k, h, ?_⟩
  intro q u job
  have mem := List.mem_toFinset.mpr job
  obtain ⟨a, b, c⟩ := hk _ mem
  exact ⟨a, b, c, (m.depth _ job).1, (m.depth _ job).2, hM _ mem, hb _ mem⟩

/-- Local hypotheses on the actual stencil, independent of the choices of
integer cut coordinates. The final states only need to be recognized for
the indicated surviving words and scaled centers. -/
structure Checks (root : BoxFrame M) (tag : root.ι → Bool) (r b n : ℕ) (gap σ : ℝ)
    (realizes : ℕ → Comb M → Projected → Prop) (solid : ℝ → ℝ → Prop) : Prop where
  clear : ∀ c, CloseRows (T.rows m.D (-W.R)) (T.sharedRow m.D (-W.R) m.v) n σ c →
    ∀ {h u j}, (h, u, some j) ∈ T.plan.jobs →
      (root.node (rowSeams M c) h).Clearance r b true (c h)
  ends : ∀ c, CloseRows (T.rows m.D (-W.R)) (T.sharedRow m.D (-W.R) m.v) n σ c →
    (∀ {h u j}, (h, u, some j) ∈ T.plan.jobs →
      (root.node (rowSeams M c) h).Clear r (rowSeams M c h)) →
    ∀ {q u}, (q, u, none) ∈ T.plan.jobs →
    ∀ slab : T.plan.TerminalSlabs m.D (-W.R) m.anchor m.p X
      (T.plan.menuTolerance T.plan.fixed.s) solid q u,
    let y := root.node (rowSeams M c) q
    let stop := fun N ↦ Projected.live realizes gap T.plan.fixed.d N []
    BoxFrame.Margins r b n σ stop (fun _ ↦ True) y (T.sharedPath m.v q u) ∧
      ∀ cs, Follows n σ (T.sharedPath m.v q u) cs → y.Free r stop cs →
        Pattern.Exterior (m.histories slab).some root tag
          (branchCuts (rowSeams M c) q ++ cs) n r m.τ gap realizes

/-- Construct the placement tests of the joint reduction using the two actual
prefix ends, at any common rounding reserve below the patch radius. -/
theorem placement {ν : Type*} (t : TorusStencil) (price : ℝ → ℝ) (tips fragments : Flag t.M → ℝ)
    (F : AngularFamily ν) (D : ν → Comb t.M) (hn : 0 < n) (he : Even (t.M : ℕ))
    (hσ : σ ≤ m.ε) (gap : 2 * F.gap ≤ m.ε) (x : Bool → ℤ × ℤ)
    (center : ∀ i, pathEnd t.v (if i then t.l else t.m) = Diagram.Seam.lift t.M (x i))
    (bound : ∀ i w, |normal w (x i)| ≤ L) (room : m.Room n L t.M r F.gap)
    (hp : dist (fun i ↦ scaledCenter (n : ℝ)⁻¹ (x i)) m.p ≤ m.ε)
    {lower : ℝ} (left : ∀ i, (m.p i).1 - B ≤ lower) {solid : ℝ → ℝ → Prop}
    (remaining : ∀ x y, solid x y → lower ≤ x ∧ P.Remaining g x y)
    (checks : m.Checks (t.initial lam price tips fragments) id r b n F.gap σ
      (F.realizes D) solid) :
    Nonempty (PlacementTests T t price tips fragments n r σ F D) := by
  obtain ⟨k, hk, ok⟩ := room
  have pos : 0 < F.gap := by linarith [F.pos, F.small]
  have cen (i : Bool) : (t.initial lam price tips fragments).boxes.center i =
      Diagram.Seam.lift t.M (x i) := by
    cases i
    · exact center false
    · exact center true
  refine ⟨⟨K, levels, walls, X, G, P, W, B, g, hB, hg, m.anchor, m.p, m.D, m.fit, lower,
    solid, left, remaining, b, _, m.patch.robust
      (frame := t.initial lam price tips fragments) (realizes := F.realizes D)
      (solid := solid) (δ := P.H / 4) (γ := m.γ) (a := m.anchor)
      (b := b) (r := r) hσ m.paths (Equiv.refl Bool) he x cen
      bound hn hk hp pos gap ok checks.clear ?_⟩⟩
  intro c hc clear q u job slab
  obtain ⟨margins, finish⟩ := checks.ends c hc clear job slab
  exact ⟨margins, fun cs follows free ↦ ⟨_, finish cs follows free⟩⟩

end FrozenMenu

/-- One period threshold for all the charts, including movement of the
probe within the common reserve. -/
theorem FrozenAtlas.eventually_room {Z : Bool → Pattern lam c₀}
    {H : ∀ o, J → BranchCuts.Guard ProbePair (Z o).plan.cutKeys.card}
    {V : ∀ o, Set (ProbePair × (Z o).CutVector)}
    (f : W.FrozenAtlas hB hg R A Z H V) (hn : 0 < n) (L r : ℕ) (gap : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ z ∈ K, ∃ m ∈ f.menus, f.reserve ≤ m.2.ε ∧ m.2.Room n L M r gap ∧
      ∀ q, dist q z ≤ f.reserve → dist q m.2.p ≤ m.2.ε := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ m ∈ f.menus, m.2.Room n L M r gap :=
    f.menus.eventually_all.mpr fun m _ ↦ m.2.eventually_room hn L r gap
  filter_upwards [h] with M hm z hz
  obtain ⟨m, mem, move⟩ := f.moving hz
  exact ⟨m, mem, f.bound m mem, hm m mem, move⟩

/-- Choose the order and the nominal menu once for a pair of probes. The same menu
then works for every sufficiently large period of a projecting sequence. The
hypotheses left at each volume only concern physical tests at that menu. -/
theorem FrozenAtlas.project {Z : Bool → Pattern lam c₀}
    {H : ∀ o, J → BranchCuts.Guard ProbePair (Z o).plan.cutKeys.card}
    {V : ∀ o, Set (ProbePair × (Z o).CutVector)}
    (f : W.FrozenAtlas hB hg R A Z H V) {z : ProbePair} (hz : z ∈ K)
    {seq : ℕ → TorusStencil} {ρ : PlaneTrace.Routes} (projects : ρ.Projects seq)
    (grows : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (even : ∀ j, Even ((seq j).M : ℕ)) (hn : 0 < n) (hσ : σ ≤ f.reserve)
    (hp : dist (fun i : Bool ↦ scaledCenter (n : ℝ)⁻¹
      (PlaneTrace.endpoint ρ.x (if i then ρ.l else ρ.m))) z ≤ f.reserve)
    {ν : Type*} (F : AngularFamily ν) (gap : 2 * F.gap ≤ f.reserve)
    (price : ℝ → ℝ) (tips fragments : ∀ j, Flag (seq j).M → ℝ)
    (D : ∀ j, ν → Comb (seq j).M) (r b : ℕ) :
    ∃ m ∈ f.menus, ∀ᶠ j in atTop, ∀ (lower : ℝ) (solid : ℝ → ℝ → Prop),
      (∀ i, (m.2.p i).1 - B ≤ lower) →
      (∀ x y, solid x y → lower ≤ x ∧ P.Remaining g x y) →
      m.2.Checks ((seq j).initial lam price (tips j) (fragments j)) id r b n F.gap σ
        (F.realizes (D j)) solid →
      Nonempty (PlacementTests (Z m.1) (seq j) price (tips j) (fragments j) n r σ F (D j)) := by
  let x := fun i : Bool ↦ PlaneTrace.endpoint ρ.x (if i then ρ.l else ρ.m)
  have size : ∀ᶠ L : ℕ in atTop, ∀ i w : Bool, |normal w (x i)| ≤ (L : ℤ) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun w ↦ ?_
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨L, bound⟩ := size.exists
  obtain ⟨m, mem, move⟩ := f.moving hz
  have h := f.bound m mem
  refine ⟨m, mem, ?_⟩
  filter_upwards [projects, grows.eventually (m.2.eventually_room hn L r F.gap)] with j hj room
  intro lower solid left remaining checks
  refine m.2.placement (seq j) price (tips j) (fragments j) F (D j) hn (even j)
    (hσ.trans h) (gap.trans h) x ?_ bound room (move _ hp) left remaining checks
  intro i
  rw [hj.1, hj.2.1, hj.2.2.1, ← PlaneTrace.tile_endpoint]
  rfl

end StatMech.Tiles.MarkerChart.Window
