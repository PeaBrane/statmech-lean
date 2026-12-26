module

public import StatMech.FK.Tiles.RouteExits
public import StatMech.FK.Tiles.CutoffBaseline
public import StatMech.FK.Tiles.SlitCosts
public import StatMech.FK.Tiles.BankAnnuli
public import StatMech.FK.Tiles.SiteCount
public import StatMech.FK.Tiles.PrefixClearance
public import StatMech.FK.Tiles.ScheduledSample

/-!
# Joint data on a schedule of the actual eight-term stencil

Fix a single stencil and one set of price functions. Start the schedule
with the occurrences on the original polygon, splitting them along the
actual seams. The common lower cost uses the same prices as every leaf.
The tests below concern the terminal FK laws and the original switch
reading. The angular inequality and the plane identifications are separate.
-/

@[expose] public section
noncomputable section
open Real Finset Classical MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram Diagram.Inventory Diagram.BoxFrame Fold AngularFamily AngularFamily.Schedule

variable {lam c₀ C A K δ ε Z : ℝ} {n k r j width h d : ℕ}
  {u v : ChargeList lam} {P : Pattern lam c₀} {X : TestRange} {Y : TestCosts}
  {t : TorusStencil} {B : FeatureCosts} {T R : Flag t.M → ℝ}
  {W : Finset (WallInterval t.M)} {J α : Type}

/-- Polygon, its actual walls, and the paths before inserting the marked edges. -/
structure RootRoutes (t : TorusStencil) (lam : ℝ) (u v : ChargeList lam)
    (r j k : ℕ) (W : Finset (WallInterval t.M)) where
  route : PolygonRoutes t.M (Fin j)
  a : Fin 4 → Fin 4
  polygon : t.D.Polygon lam r route a u v
  short : ∀ i, RunBound (route.short i) k
  distant : ∀ i, RunBound (route.distant i) k
  first : RunBound t.l k
  second : RunBound t.m k
  exits : t.PrefixExits lam r route a
  apart : ∀ e i l : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
    (t.m ++ List.replicate l t.b) t.b
  separated : WallInterval.Separated r W
  wall : t.D.wall = WallInterval.wall W

variable (y : TestBudget P u v X Y C A K) (g : t.RootRoutes lam u v r j k W)

theorem RootRoutes.geom (g : t.RootRoutes lam u v r j k W)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    Geometry lam (u.entries.card + v.entries.card) r t.D t.v t.l t.m t.a t.b
      (polygonBank g.route.vertex g.a 0 false) (polygonBank g.route.vertex g.a 0 true) :=
  (g.exits.geometry_sources g.polygon h₀ h₁ le_rfl g.apart).1

/-- There is no choice of independent terminal multisets. -/
def TestBudget.stock (y : TestBudget P u v X Y C A K) (g : t.RootRoutes lam u v r j k W)
    (B : FeatureCosts) (T R : Flag t.M → ℝ) (n : ℕ) : AxisInventory t.M :=
  initialInventory (B.G lam n) T R (g.geom y.pos y.upper) W

/-- The concrete list of terms used both for placement and for fixed-mesh readout. -/
def TestBudget.terms (y : TestBudget P u v X Y C A K) (g : t.RootRoutes lam u v r j k W)
    (B : FeatureCosts) (T R : Flag t.M → ℝ) (n : ℕ) (S : Schedule J α h d) (x : J → ℤ)
    (p : Address J α h d) : Comb t.M :=
  (S.frame (t.initial lam (B.G lam n) T R) x (y.stock g B T R n) n p).terms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {χ : Ω → Tile t.M → Bool} {q s : Tile t.M ⊕ Flag t.M → ℕ}

/-- The common baseline uses a single switch reading and separate, possibly unequal
cutoffs. The fragment comparison and point and tip estimates are still required. -/
structure RootEvents (g : t.RootRoutes lam u v r j k W) (B : FeatureCosts)
    (T R : Flag t.M → ℝ) (n : ℕ) (X : TestRange) (Y : TestCosts) (Z : ℝ)
    (μ : Measure Ω) (χ : Ω → Tile t.M → Bool) (q s : Tile t.M ⊕ Flag t.M → ℕ) where
  measurable : Measurable χ
  apart : ∀ i ∈ t.D.rootSites, ∀ l ∈ t.D.rootSites, i ≠ l →
    Disjoint (pointBox (s i) (rootCenter i)) (cutoffBox (q l) l)
  size : 2 * W.card ≤ X.sites
  c : ℝ
  loss : ℝ
  cost : loss + c ≤ Y.collar
  density : ∀ i ∈ t.D.rootSites,
    LowerDensity (switchMarginal μ χ) (cutoffBox (q i) i) (pointBox (s i) (rootCenter i)) c
  point : ∀ i, B.F lam n (lam * g.route.weight i) ≤
    (∫ ω, t.D.cutoffFactor lam (q (.inl (g.route.point i))) (.inl (g.route.point i)) (χ ω) ∂μ) *
      exp loss
  tip : ∀ z ∈ t.D.tipEnds, exp (T z) ≤
    (∫ ω, t.D.cutoffFactor lam (q (.inr z)) (.inr z) (χ ω) ∂μ) * exp loss
  surface : (∏ z ∈ W, exp (R (z.tip (z.initialBank t.D)))) ≤ Z * exp Y.surface

/-- Analytic inputs for a single terminal term. Counts and the comparison
for every mark and point follow from the schedule and the two crossing estimates.
The isolated slit comparisons retain the original prices and parity. -/
structure TerminalEstimates {M : ℕ} [NeZero M] (D : Diagram M) (lam C L δ P Q : ℝ)
    (G : ℝ → ℝ) (T F : Flag M → ℝ) (S B J r : ℕ) (R : Finset (WallInterval M))
    (a : WallInterval M → SlitCopy M) (regular : D.Regular r) (cap : Flag M → Flag M)
    (c k : ℝ) (tipLoss surfaceLoss : Bool → ℝ) where
  caps : D.Caps cap
  shells : D.LeafShellTails lam cap (checker regular.even 0) r (leafShellRate lam S) C
  passage : ∀ centers : Fin J → Tile M,
    (∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1) →
    ∀ i (k : ℕ), D.bondMean lam cap (checker regular.even 0)
      (fun τ ↦ if k ≤ D.patchCount (patchGrid B r centers i) τ then 1 else 0) ≤
      exp L * exp (-((PassageCover.rate lam δ (patchGridCount B J) + log 2) * k))
  mark : ∀ f, D.Mark f → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inl f)) ≤ exp (D.markCost lam P Q f + L)
  point : ∀ v, D.Point v → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inr v)) ≤ exp (G (D.charge v) + L)
  prices : SlitEstimates D lam c k r (2 + S + S / 2) cap (checker regular.even 0) R a T F
    tipLoss surfaceLoss

include y g in
/-- A joint lattice witness for this exact schedule. One cover at the root suffices.
The analytic tests can use the transported slit census, but cannot change the prices. -/
def TestBudget.scheduledData (S : Schedule J α h d) (x : J → ℤ)
    (root : RootEvents g B T R n X Y Z μ χ q s)
    (placement : PlacementTests P t (B.G lam n) T R n r ε S.family (y.terms g B T R n S x))
    (fine : S.Fine n r) (radius : 8 ≤ r) (hr : r ≤ n)
    (hw : width ≤ X.width) (hc : 1 ≤ X.count)
    (room : P.boxes 1 * (2 * (width * r) + 1) < t.M)
    (support : BoxSupported (width * r) 1 (t.initial lam (B.G lam n) T R).terms)
    (clear : ∀ xs i, xs.length < h → S.enabled xs i →
      (trunk (t.initial lam (B.G lam n) T R) x xs).Clear r (seam t.M x i))
    (entries : S.Entries (t.initial lam (B.G lam n) T R) x (y.stock g B T R n) n r)
    (crossing : CollarCrossings (2 * cos lam)) (hcros : crossing.cost ≤ Y.leaf)
    {slits : ℕ} (nw : W.card ≤ slits)
    (budget : siteBound (u.entries.card + v.entries.card) slits h d ≤ X.sites)
    {c k' : ℝ} {t' f' : Bool → ℝ}
    (price : slitCost lam c k' (2 + X.sites + X.sites / 2) (X.sites / 2) t' f' ≤ Y.leaf)
    (events : ∀ p e U, S.family.Live p e U → U.Safe S.family.gap → e = 0 ∨ U.copies = [] →
      ∀ H : Finset (WallInterval t.M), H.card ≤ W.card * 2 ^ (h + d) →
      ∀ (a : WallInterval t.M → SlitCopy t.M) (w : SharedCopies t.D (B.G lam n) T R
        (y.terms g B T R n S x p) (S.labels x (y.stock g B T R n) n p)),
      (∀ l, ∀ hl : l ∈ y.terms g B T R n S x p, l.2.Regular r ∧ (w.record l hl).Census r H a) →
      ∀ l ∈ y.terms g B T R n S x p, ∀ reg : l.2.Regular r,
        ∃ cap, Nonempty (TerminalEstimates l.2 lam X.shell Y.leaf δ (B.P n) (B.Q lam n)
          (B.G lam n) T R X.sites width (P.boxes 1) r H a reg cap c k' t' f')) :
    LatticeData P t T R A δ K (Z * ∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) ε n k B u v
      S.family (y.terms g B T R n S x) where
  root := rfl
  r := r
  j := j
  route := g.route
  a := g.a
  polygon := g.polygon
  short := g.short
  distant := g.distant
  first := g.first
  second := g.second
  start := g.exits.start
  left := g.exits.left g.polygon y.pos
  right := g.exits.right g.polygon y.pos
  apart := g.apart
  lower := y.lower_cutoff_density g.polygon root.measurable root.apart g.separated g.wall
    root.size root.cost root.density root.point root.tip root.surface
  placement := placement
  width := width
  count := 1
  radius := radius
  room := room
  support := support
  growth := fun _ _ act _ supp lo ↦ S.frame_growth _ x (y.stock g B T R n) n act supp lo
  band := fun _ _ act ↦ Classical.choice (entries.band fine act)
  stop := by
    apply y.stop (D := y.terms g B T R n S x) (F := S.family) (T := T) (R := R) hr hw hc room
    intro p e U live safe last l hl
    have origin : (y.stock g B T R n).Realized t.D (B.G lam n) T R r
        (t.initial lam (B.G lam n) T R) :=
      initial_realized (g.geom y.pos y.upper) _ _ _ g.separated g.wall
    obtain ⟨H, a, w, size, census⟩ := entries.census_of_prefixes fine origin clear live
    obtain ⟨reg, check⟩ := census l hl
    obtain ⟨cap, ⟨z⟩⟩ := events p e U live safe last H size a w census l hl reg
    have cnt := Entries.site_counts (g.geom y.pos y.upper) g.separated g.wall nw
      entries fine (S.clearAlong_of_axisReach clear) live l hl
    have hs := (check.separated.counts check.wall).1.symm.trans_le (cnt.2.trans budget)
    have tests := check.leafEvents y.pos y.upper reg z.caps (cnt.1.trans budget) hs price
      z.prices z.shells (crossing.barrier hcros radius reg z.caps) z.passage z.mark z.point
    exact ⟨X.sites, le_rfl, cap, ⟨tests.tests y.pos y.upper (w.record l hl) check⟩⟩

end StatMech.Tiles.TorusStencil
