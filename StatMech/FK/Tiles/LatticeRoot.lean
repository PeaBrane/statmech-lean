module

public import StatMech.FK.Tiles.LatticeMenu
public import StatMech.FK.Tiles.AngularFamily

/-!
# From rounded polygon data to the common finite inputs

The choice of menu precedes lattice placement. The only string budget is a fixed
number of straight runs per path. Take the torus large after fixing the mesh. For
the diagonal inequalities it suffices to know one finite graph of limiting norms,
with their plane angular inequalities at active nodes. No sign assumption is made
at internal nodes.

The geometric hypotheses include robust margins, a match of surviving boxes to
the grid and the realization of exterior states. The probabilistic leaf comparisons
and the plane lower estimate must use the same charges and feature costs.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset Classical
namespace StatMech.Tiles
open Diagram Diagram.Inventory Fold

namespace TorusStencil

variable {lam c₀ A δ K b C ε : ℝ} {n k : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {P : Pattern lam c₀} {ν : Type*} {F : AngularFamily ν} {t : TorusStencil}
  {D : ν → Comb t.M} {T R : Flag t.M → ℝ}

/-- Use the same four choices at the first path end and the same two at
the second on every torus, even when terms in the expansion coincide. -/
def initial (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ) (T R : Flag t.M → ℝ) :
    BoxFrame t.M where
  ι := Bool
  boxes := StencilBoxes.boxes (t.labeled G T R).D lam t.v t.l t.m t.a t.b
  terms := (t.labeled G T R).D.stencilTerms lam t.v t.l t.m t.a t.b
  perm := StencilBoxes.terms_perm _ _ _ _ _ _ _

/-- Total budget of forbidden string lines using the two original charge lists. -/
def Pattern.lines (P : Pattern lam c₀) (u v : ChargeList lam) (k : ℕ) : ℕ :=
  P.obstruction ((u.entries.card + v.entries.card + 6) * k + 2)

/-- One mesh threshold suffices for finitely many patterns and all displacements
with a common rounding reserve, regardless of the lengths of the paths. -/
theorem eventually_room {ι : Type*} [Finite ι] (p : ι → Pattern lam c₀)
    (u v : ChargeList lam) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ i,
      ((p i).lines u v k : ℝ) + 1 ≤ ε * n := by
  refine (eventually_gt_atTop 0).and (eventually_all.mpr fun i ↦ ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((((p i).lines u v k : ℝ) + 1) / ε))] with n hn
  rwa [mul_comm ε, ← div_le_iff₀ hε]

/-- The part of a placement that is checked in real and integer coordinates.
The atlas and all seeds are for the same two original boxes. -/
structure PlacementTests (P : Pattern lam c₀) (t : TorusStencil) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) (n r : ℕ) (ε : ℝ) (F : AngularFamily ν)
    (D : ν → Comb t.M) where
  compact : Set ProbePair
  levels : Finset ℝ
  walls : Finset ℝ
  X : ℝ
  step : ℝ
  bands : ProbeBands compact levels walls X step
  W : MarkerChart.Window bands
  U : ℝ
  g : ℝ
  nonneg : 0 ≤ U
  pos : 0 < g
  a : ProbePair
  probe : ProbePair
  chart : CellChart ℕ
  fits : W.Fits nonneg pos a probe P chart
  L : ℝ
  solid : ℝ → ℝ → Prop
  left : ∀ i, (probe i).1 - U ≤ L
  remaining : ∀ x z, solid x z → L ≤ x ∧ bands.Remaining g x z
  bound : ℕ
  target : P.Targets chart (-W.R) probe X ε
  robust : P.Robust (t.initial lam G T R) id r bound n F.gap ε (F.realizes D)
    chart (-W.R) a probe X solid target

/-- Physical data at one volume, with only a straight-run bound at the root.
In particular no `Placed`, `Labeled`, `Inputs` or `Scheme` field is required. -/
structure LatticeData (P : Pattern lam c₀) (t : TorusStencil) (T R : Flag t.M → ℝ)
    (A δ K b ε : ℝ) (n k : ℕ) (B : FeatureCosts) (u v : ChargeList lam)
    (F : AngularFamily ν) (D : ν → Comb t.M) where
  root : D F.root = (t.initial lam (B.G lam n) T R).terms
  r : ℕ
  j : ℕ
  route : PolygonRoutes t.M (Fin j)
  a : Fin 4 → Fin 4
  polygon : t.D.Polygon lam r route a u v
  short : ∀ i, RunBound (route.short i) k
  distant : ∀ i, RunBound (route.distant i) k
  first : RunBound t.l k
  second : RunBound t.m k
  start : t.v = route.vertex 0
  left : ∀ e i : Fin 2,
    t.D.Leaves r t.v (t.l ++ List.replicate i (t.a e)) (t.a e) (polygonBank route.vertex a 0 false)
  right : ∀ i : Fin 2, t.D.Leaves r t.v (t.m ++ List.replicate i t.b) t.b
    (polygonBank route.vertex a 0 true)
  apart : ∀ e i j : Fin 2, Apart r t.v (t.l ++ List.replicate i (t.a e)) (t.a e)
    (t.m ++ List.replicate j t.b) t.b
  lower : exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤ b * exp K
  placement : PlacementTests P t (B.G lam n) T R n r ε F D
  width : ℕ
  count : ℕ
  radius : 8 ≤ r
  room : count * 2 ^ (P.plan.fixed.size - 1) * (2 * (width * r) + 1) < t.M
  support : BoxSupported (width * r) count (D F.root)
  growth : ∀ p c, F.Active p c → ∀ j, BoxSupported (width * r) j (D p) →
    ∀ lo, BoxSupported (width * r) (2 * j) (D (F.child p lo))
  stop : ∀ p d I, F.Live p d I → I.Safe F.gap → d = 0 ∨ I.copies = [] →
    AtLeaf lam A δ K n r (B.P n) (B.Q lam n) (B.G lam n) width
      (count * 2 ^ (P.plan.fixed.size - 1)) (D p)
  band : ∀ p c, F.Active p c →
    PlacedBand r (D p) (D (F.child p true)) (D (F.child p false))

/-- Build a drawing for the direct plane comparison. No torus root partition
estimate or loss depending on the size of the torus is used. -/
theorem LatticeData.drawing (z : LatticeData P t T R A δ K b ε n k B u v F D)
    (hn : 0 < n) (mesh : (P.lines u v k : ℝ) + 1 ≤ ε * n)
    (room : P.lines u v k < t.M / 2)
    (hC : 0 ≤ C) (hK : P.plan.inventoryBound * (C + log 2) ≤ K)
    (ha : Design.Angular lam (F.ext D C (lam / π) n)) :
    Nonempty (t.Drawing P A δ K n B u v T R b) := by
  have h := z.placement
  obtain ⟨placed⟩ := h.robust.place h.fits h.left h.remaining z.polygon.even hn
    (card_stringLines_labeled z.polygon z.short z.distant z.first z.second (B.G lam n) T R)
    room mesh
  refine ⟨⟨z.r, z.j, z.route, z.a, z.polygon, z.start, z.left, z.right, z.apart,
    z.lower, _, ?_, ha⟩⟩
  refine {
    gap := F.gap, width := F.width, pos := F.pos, small := F.small,
    realizes := F.realizes D, placed := placed, overhead := C + log 2,
    nonneg := add_nonneg hC (log_pos one_lt_two).le, cost := hK,
    B := z.width, T := z.count, radius := z.radius, room := z.room,
    support := ?_, growth := ?_, stop := ?_, step := F.rule D C (lam / π) n, band := ?_ }
  · have hsup := z.support
    rw [z.root] at hsup
    exact hsup
  · rintro S e L V ⟨i, rfl, rfl, rfl, rfl⟩ j hj
    exact ⟨z.growth _ _ i.property j hj true, z.growth _ _ i.property j hj false⟩
  · rintro d S I ⟨p, h, rfl⟩
    exact z.stop p d I h
  · intro S e L V h
    refine Classical.choice ?_
    obtain ⟨i, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨z.band _ _ i.property⟩

end TorusStencil
end StatMech.Tiles
