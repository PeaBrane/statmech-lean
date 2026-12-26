module

public import StatMech.FK.Tiles.ScheduledData
public import StatMech.FK.Tiles.Discarded

/-!
# A drawing from a single selected tree

Use the actual retained entries with their angular products. The other child
of each terminal axis fold is tested as a leaf. Neither alternative roundings
nor diagonal tests on an unselected sibling enter this construction.
-/

@[expose] public section
noncomputable section
open Real Finset Classical MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram Diagram.Inventory Diagram.BoxFrame Fold AngularFamily AngularFamily.Schedule

variable {lam c₀ C A K δ Z b : ℝ} {n k r j width h d : ℕ}
  {u v : ChargeList lam} {P : Pattern lam c₀} {X : TestRange} {Y : TestCosts}
  {t : TorusStencil} {B : FeatureCosts} {T R : Flag t.M → ℝ}
  {W : Finset (WallInterval t.M)} {J α : Type}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {χ : Ω → Tile t.M → Bool} {q s : Tile t.M ⊕ Flag t.M → ℕ}

/-- Full terminal test on the actual sibling, with the same support and price budget. -/
def Pattern.sibling (P : Pattern lam c₀) (A δ K : ℝ) (n r width : ℕ)
    (B : FeatureCosts) {M : ℕ} [NeZero M] (N : Comb M) : Prop :=
  AtLeaf lam A δ K n r (B.P n) (B.Q lam n) (B.G lam n) width (P.boxes 1) N

/-- The chosen placement uses an ordinary schedule for all retained entries.
Only the extra empty-list states are paid directly at their leaves. -/
theorem TestBudget.chosenDrawing (y : TestBudget P u v X Y C A K)
    (g : t.RootRoutes lam u v r j k W) (S : Schedule J α h d) (x : J → ℤ)
    (root : RootEvents g B T R n X Y Z μ χ q s)
    (baseline : Z * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) ≤ b)
    (fine : S.Fine n r) (radius : 8 ≤ r)
    (room : P.boxes 1 * (2 * (width * r) + 1) < t.M)
    (support : BoxSupported (width * r) 1 (t.initial lam (B.G lam n) T R).terms)
    (entries : S.Entries (t.initial lam (B.G lam n) T R) x (y.stock g B T R n) n r)
    (placed : P.plan.Placed r (t.initial lam (B.G lam n) T R).terms
      (Projected.live (Projected.withStops (S.family.realizes (y.terms g B T R n S x))
        P.plan.fixed.d (P.sibling A δ K n r width B)) S.family.gap))
    (stop : ∀ p e U, S.family.Live p e U → U.Safe S.family.gap → e = 0 ∨ U.copies = [] →
      P.sibling A δ K n r width B (y.terms g B T R n S x p))
    (hC : 0 ≤ C) (hK : P.plan.inventoryBound * (C + log 2) ≤ K)
    (ha : Design.Angular lam (S.family.ext (y.terms g B T R n S x) C (lam / π) n)) :
    Nonempty (t.Drawing P A δ K n B u v T R b) := by
  have lower := y.lower_cutoff_density g.polygon root.measurable root.apart g.separated g.wall
    root.size root.cost root.density root.point root.tip root.surface
  let D := y.terms g B T R n S x
  refine ⟨⟨r, j, g.route, g.a, g.polygon, g.exits.start, g.exits.left g.polygon y.pos,
    g.exits.right g.polygon y.pos, g.apart,
    lower.trans (mul_le_mul_of_nonneg_right baseline (exp_pos _).le), _, ?_, ha⟩⟩
  refine {
    gap := S.family.gap, width := S.family.width, pos := S.family.pos, small := S.family.small,
    realizes := Projected.withStops (S.family.realizes D) P.plan.fixed.d
      (P.sibling A δ K n r width B), placed := placed, overhead := C + log 2,
    nonneg := add_nonneg hC (log_pos one_lt_two).le, cost := hK,
    B := width, T := 1, radius := radius, room := room, support := support, growth := ?_,
    stop := ?_, step := ?_,
    band := ?_ }
  · rintro N e L V ⟨i, rfl, rfl, rfl, rfl⟩ j hj
    exact ⟨S.frame_growth _ x (y.stock g B T R n) n i.property hj true,
      S.frame_growth _ x (y.stock g B T R n) n i.property hj false⟩
  · rintro e N U (⟨p, live, rfl⟩ | ⟨_, _, paid⟩) safe last
    · exact stop p e U live safe last
    exact paid
  · apply Projected.Rule.withStops
    exact S.family.rule D C (lam / π) n
  · intro N e L V hh
    refine Classical.choice ?_
    obtain ⟨i, rfl, rfl, rfl, rfl⟩ := hh
    exact entries.band fine i.property

end StatMech.Tiles.TorusStencil
