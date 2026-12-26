module

public import StatMech.FK.Tiles.LeafAssembly
public import StatMech.FK.Tiles.LowerCollars
public import StatMech.FK.Tiles.UniformLattice

/-!
# Uniform expenses for the polygon and the terminal diagrams

Fix the shell prefactor before the Hölder loss. The logarithmic costs of the
passage tests may depend on that loss. Taking finitely many upper bounds avoids
changing the tail rates when the number of sites or support boxes varies.

The root and terminal tests use the same prices. The placement, the tests on the
actual laws and the plane angular inequalities still have to be supplied.
-/

@[expose] public section
noncomputable section
open Real Filter Finset MeasureTheory Classical
namespace StatMech.Tiles.TorusStencil
open Diagram PlaneTrace LocalLaw

variable {lam c₀ A A₀ δ K C ε b : ℝ} {n k r width count : ℕ} {B : FeatureCosts}
  {u v : ChargeList lam} {ι ν : Type*} {P : Pattern lam c₀} {t : TorusStencil}
  {F : AngularFamily ν} {D : ν → Comb t.M} {T R : Flag t.M → ℝ}

/-- A shell prefactor and bounds on sites (including tips), support widths and
initial cover sizes. The tree can increase the number of boxes. -/
structure TestRange where
  shell : ℝ
  one : 1 ≤ shell
  sites : ℕ
  width : ℕ
  count : ℕ

/-- Logarithmic allowances fixed after the loss and before the mesh. -/
structure TestCosts where
  leaf : ℝ
  nonneg : 0 ≤ leaf
  collar : ℝ
  surface : ℝ

/-- Cover size after allowing for all the doublings on a branch of this plan. -/
def Pattern.boxes (P : Pattern lam c₀) (count : ℕ) : ℕ :=
  count * 2 ^ (P.plan.fixed.size - 1)

/-- One choice of exponent and expense for all the tests of a chart. -/
structure TestBudget (P : Pattern lam c₀) (u v : ChargeList lam) (X : TestRange)
    (Y : TestCosts) (C A K : ℝ) : Prop where
  pos : 0 < lam
  upper : lam ≤ π / 3
  exponent : leafExponent X.shell ≤ A
  angular : P.plan.inventoryBound * (C + log 2) ≤ K
  root : ∀ j ≤ X.sites,
    Y.surface + ((u.entries.card + v.entries.card + j : ℕ) : ℝ) * Y.collar ≤ K
  terminal : ∀ s ≤ X.sites, ∀ w ≤ X.width, ∀ m ≤ X.count,
    leafConstant lam Y.leaf s w (P.boxes m) ≤ K

variable {X : TestRange} {Y : TestCosts}

/-- The root lower field of `LatticeData` from conditional one-site comparisons
and the isolated fragment product. It suffices that the finite marginal accounts
for a lower bound on the common plane denominator. -/
theorem TestBudget.lower (h : TestBudget P u v X Y C A K)
    {j q : ℕ} {route : PolygonRoutes t.M (Fin j)} {a : Fin 4 → Fin 4}
    {Z : ℝ} {w : (Tile t.M → Bool) → ℝ} (polygon : t.D.Polygon lam r route a u v)
    (tips : t.D.tipEnds.card ≤ X.sites) (reg : t.D.Regular q) (hq : q ≤ r)
    (hw : 0 < ∑ σ, w σ)
    (localTest : ∀ i ∈ t.D.rootSites, LowerCollar w (pointBox r (rootCenter i))
      (t.D.rootFactor lam q i) (t.D.rootLog (B.G lam n) T i - Y.collar))
    (surface : (∏ y ∈ t.D.fragmentEnds, exp (R y)) ≤ Z * exp Y.surface)
    (base : Z * ((∑ σ, w σ * t.D.rootTilt lam q σ) / ∑ σ, w σ) ≤ b) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤ b * exp K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right base (exp_pos _).le)
  exact polygon.root_lower h.pos h.upper reg hq hw localTest surface rfl (h.root _ tips)

/-- After fixing the mesh, the same period threshold gives room for every
allowed support cover and cutoff, including choices that vary with the period. -/
theorem TestRange.eventually_room (X : TestRange) (P : Pattern lam c₀) (n : ℕ)
    {M : ℕ → ℕ} (grows : Tendsto M atTop atTop) :
    ∀ᶠ j in atTop, ∀ r ≤ n, ∀ w ≤ X.width, ∀ m ≤ X.count,
      P.boxes m * (2 * (w * r) + 1) < M j := by
  filter_upwards [grows.eventually (eventually_gt_atTop
    (P.boxes X.count * (2 * (X.width * n) + 1)))] with j hj r hr w hw m hm
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hr)) _)) hj

/-- The `stop` field of `LatticeData`. Each summand can use its own site bound
and cap, both chosen before the supporting centers. The rates use the actual
cover parameters of this realization. -/
theorem TestBudget.stop (h : TestBudget P u v X Y C A K)
    (hr : r ≤ n) (hw : width ≤ X.width) (hc : count ≤ X.count)
    (room : P.boxes count * (2 * (width * r) + 1) < t.M)
    (tests : ∀ p d I, F.Live p d I → I.Safe F.gap → d = 0 ∨ I.copies = [] →
      ∀ a ∈ D p, ∃ s ≤ X.sites, ∃ cap, Nonempty (LeafTests t.D a.2 lam X.shell Y.leaf δ
        (B.P n) (B.Q lam n) (B.G lam n) T R s width (P.boxes count) r cap)) :
    ∀ p d I, F.Live p d I → I.Safe F.gap → d = 0 ∨ I.copies = [] →
      AtLeaf lam A δ K n r (B.P n) (B.Q lam n) (B.G lam n) width (P.boxes count) (D p) := by
  intro p d I live safe last a ha
  obtain ⟨s, hs, cap, ⟨z⟩⟩ := tests p d I live safe last a ha
  intro centers support
  exact ⟨cap, _, z.data h.pos h.upper X.one Y.nonneg h.exponent
    (h.terminal s hs width hw count hc) hr room centers support⟩

private theorem eventually_testBudget [Finite ι] (p : ι → Pattern lam c₀)
    (u v : ChargeList lam) (X : TestRange) (Y : TestCosts) (C : ℝ)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hA : leafExponent X.shell ≤ A) :
    ∀ᶠ K in atTop, ∀ i, TestBudget (p i) u v X Y C A K := by
  refine eventually_all.mpr fun i ↦ ?_
  have root : ∀ᶠ K in atTop, ∀ j ∈ range (X.sites + 1),
      Y.surface + ((u.entries.card + v.entries.card + j : ℕ) : ℝ) * Y.collar ≤ K :=
    (eventually_all_finset _).mpr fun _ _ ↦ eventually_ge_atTop _
  have leaf : ∀ᶠ K in atTop, ∀ s ∈ range (X.sites + 1), ∀ w ∈ range (X.width + 1),
      ∀ m ∈ range (X.count + 1), leafConstant lam Y.leaf s w ((p i).boxes m) ≤ K :=
    (eventually_all_finset _).mpr fun _ _ ↦ (eventually_all_finset _).mpr fun _ _ ↦
      (eventually_all_finset _).mpr fun _ _ ↦ eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop ((p i).plan.inventoryBound * (C + log 2)), root, leaf]
    with K ha hr hl
  simp only [mem_range, Nat.lt_succ_iff] at hr hl
  exact ⟨h₀, h₁, hA, ha, hr, hl⟩

/-- **Uniform lattice estimate with a common test budget.** First choose the
exponent and the loss. For any subsequent logarithmic test costs, all sufficiently
large expenses cover the lower, angular and terminal tests at once and give a
uniform power saving for the corresponding lattice samples. -/
theorem uniform_lattice_tests [Fintype ι] {μ : Measure Plane} [IsProbabilityMeasure μ]
    (Q : SquareLaw lam μ) (hc₀ : 0 < c₀) (h : FeatureBudget lam c₀ A₀ B)
    (p : ι → Pattern lam c₀) (u v : ChargeList lam) (k : ℕ)
    (hC : 0 ≤ C) (hε : 0 < ε) (X : TestRange) :
    ∃ A > A₀, ∃ δ > 0, ∀ Y : TestCosts, ∃ K₀ ≥ 0, ∀ K ≥ K₀,
      (∀ i, TestBudget (p i) u v X Y C A K) ∧ ∃ c > 0,
        (∀ᶠ n in atTop, ∀ z : LatticeSample Q p A δ K C ε n k B u v,
          ‖z.value‖ ≤ c * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
        ∀ ξ > 0, ∀ᶠ n in atTop, ∀ z : LatticeSample Q p A δ K C ε n k B u v,
          (n : ℝ) ^ 2 * ‖z.value‖ < ξ := by
  let A := max (A₀ + 1) (leafExponent X.shell)
  have hA : A₀ < A := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hX : leafExponent X.shell ≤ A := le_max_right _ _
  have ha : 0 ≤ A := (le_max_left _ _).trans hX
  obtain ⟨δ, hδ, K₁, hK₁, bound⟩ := uniform_lattice Q hc₀ ha hA h p u v k hC hε
  refine ⟨A, hA, δ, hδ, fun Y ↦ ?_⟩
  obtain ⟨K₀, hK₀, tests⟩ := ((eventually_ge_atTop K₁).and
    (eventually_testBudget p u v X Y C Q.pos Q.upper hX)).exists
  refine ⟨K₀, hK₁.trans hK₀, fun K hK ↦ ⟨fun i ↦ ?_, bound K (hK₀.trans hK)⟩⟩
  have z := tests i
  exact ⟨Q.pos, Q.upper, hX, z.angular.trans hK, fun j hj ↦ (z.root j hj).trans hK,
    fun s hs w hw m hm ↦ (z.terminal s hs w hw m hm).trans hK⟩

end StatMech.Tiles.TorusStencil
