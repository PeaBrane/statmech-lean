module

public import StatMech.FK.Tiles.EntryPaths
public import StatMech.FK.Tiles.RootWindow
public import StatMech.FK.Tiles.ChosenDrawing
public import StatMech.FK.Tiles.ChosenLimit

/-!
# From per-period placements to a single fixed-mesh comparison

At each period the two retained paths may have different placements.
Keep a subsequence on which the whole table of chosen entries agrees,
then extract the finite sums of actual products. Both limits use the
original eight readings for the numerator. The denominator comparison
uses a single cutoff law, which can be supplied by a separate limit.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram Diagram.BoxFrame Diagram.Inventory Diagram.Inventory.Projected
open AngularFamily AngularFamily.Schedule PlaneTrace LocalLaw

variable {lam c₀ C A δ K b gap σ Z : ℝ} {n r h k width L j₀ depth : ℕ}
  {ι : Type*} {p : ι → Pattern lam c₀} {i : ι}
  {X : TestRange} {Y : TestCosts} {B : FeatureCosts} {u v : ChargeList lam}
  {J : Type} [Finite J] {seq : ℕ → TorusStencil}
  {T R : ∀ j, Flag (seq j).M → ℝ} {W : ∀ j, Finset (WallInterval (seq j).M)}
  {routes : Routes} {ports : Finset Port} {μ ν : Measure Plane}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The order is table selection, simultaneous stabilization of products, and
finally the angular test. The budgets, original prices, radius, probe pair
and cutoff law do not change when passing to a subsequence. -/
theorem TestBudget.direct_of_tables (y : TestBudget (p i) u v X Y C A K)
    (Q : SquareLaw lam μ) (hb : 0 < b) (hC : 0 ≤ C)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (proj : routes.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) ports)
    (g : ∀ j, (seq j).RootRoutes lam u v r j₀ k (W j))
    (pos : 0 < gap) (scale : Scale n r gap)
    (z : ℕ → J → ℤ) (x : J → ℝ) (hσ : 0 ≤ σ)
    (close : ∀ l, ∀ᶠ j in atTop, |(z j l : ℝ) / n - x l| ≤ σ)
    (cut : ∀ j, Tile (seq j).M ⊕ Flag (seq j).M → ℕ)
    (original : ∀ᶠ j in atTop,
      let χ := cutoffReading (seq j).M (box (depth + r))
      Nonempty (RootEvents (g j) B (T j) (R j) n X Y Z ν χ (cut j) (fun _ ↦ r)) ∧
      Z * (∫ ω, (seq j).D.cutoffTilt lam (cut j) (χ ω) ∂ν) ≤ b ∧
      (p i).boxes 1 * (2 * (width * r) + 1) < (seq j).M ∧
      BoxSupported (width * r) 1 ((seq j).initial lam (B.G lam n) (T j) (R j)).terms)
    (paths : ∀ᶠ j in atTop, ∃ H : Table J (GridCode n L) h,
      let root := (seq j).initial lam (B.G lam n) (T j) (R j)
      let inv := y.stock (g j) B (T j) (R j) n
      let S := H.schedule GridCode.decode (p i).plan.fixed.d pos scale
      H.Valid GridCode.decode root (z j) inv n r (p i).plan.fixed.d gap ∧
      (p i).Accepts root r gap ((p i).sibling A δ K n r width B)
        (H.readout GridCode.decode root (z j)) ∧
      ∀ a e U, S.family.Live a e U → U.Safe S.family.gap → e = 0 ∨ U.copies = [] →
        (p i).sibling A δ K n r width B (y.terms (g j) B (T j) (R j) n S (z j) a)) :
    ∃ (H : Table J (GridCode n L) h) (f : ℕ → ℕ) (hf : StrictMono f),
    (∃ c : J → ℤ, (∀ j l, z (f j) l = c l) ∧ ∀ l, |(c l : ℝ) / n - x l| ≤ σ) ∧
    let S := H.schedule GridCode.decode (p i).plan.fixed.d pos scale
    S.Fine n r ∧
    ∃ s : ∀ a, FixedSum (L := fun j ↦ ((seq (f j)).M : ℕ)) (fun j ↦
        y.terms (g (f j)) B (T (f j)) (R (f j)) n S (z (f j)) a),
      let ref := Q.reference (L := fun j ↦ ((seq (f j)).M : ℕ)) (hg.comp hf.tendsto_atTop)
        (fun j ↦ he (f j))
      (∀ a c, S.family.Active a c →
        ‖ref.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
          (√‖ref.total (s (S.family.child a true))‖ * √‖ref.total (s (S.family.child a false))‖)) →
      Direct p A δ K n B u v (eight (fun e l m ↦ ∫ ω, (Q.reference hg he).read
        (proj.inserted hg hd lam e l m) ω ∂μ) / (b : ℂ)) := by
  let : Finite (Table J (GridCode n L) h) := Table.finite
  obtain ⟨H, often⟩ := frequently_exists.mp paths.frequently
  obtain ⟨f, hf, choice⟩ := extraction_of_frequently_atTop often
  let S := H.schedule GridCode.decode (p i).plan.fixed.d pos scale
  have fine : S.Fine n r := (choice 0).1.fine pos scale
  let inv := fun j ↦ y.stock (g j) B (T j) (R j) n
  have pro : routes.Projects (fun j ↦ seq (f j)) := hf.tendsto_atTop.eventually proj
  have grow : Tendsto (fun j ↦ ((seq (f j)).M : ℕ)) atTop atTop := hg.comp hf.tendsto_atTop
  have fixed := hd.subseq hf
  have draw : ∀ᶠ j in atTop,
      Design.Angular lam (S.family.ext
        (y.terms (g (f j)) B (T (f j)) (R (f j)) n S (z (f j))) C (lam / π) n) →
      Nonempty ((seq (f j)).Drawing (p i) A δ K n B u v (T (f j)) (R (f j)) b) := by
    filter_upwards [hf.tendsto_atTop.eventually original] with j hj ha
    obtain ⟨⟨root⟩, base, room, support⟩ := hj
    obtain ⟨valid, accepted, stop⟩ := choice j
    obtain ⟨placed⟩ := accepted
      (S.family.realizes (y.terms (g (f j)) B (T (f j)) (R (f j)) n S (z (f j))))
      (fun _ _ e ↦ (valid.realizes_iff pos scale).mpr e)
    exact y.chosenDrawing (g (f j)) S _ root base fine scale.radius room support
      (valid.entries pos scale) placed stop hC y.angular ha
  obtain ⟨w, hw, same, sums, test⟩ :=
    direct_of_schedule (p := p) (i := i) (T := fun j ↦ T (f j)) (V := fun j ↦ R (f j))
      (B := B) Q scale.mesh hb grow (fun j ↦ he (f j)) pro fixed S (fun j ↦ inv (f j))
      (fun j ↦ z (f j)) x hσ (fun l ↦ hf.tendsto_atTop.eventually (close l))
      (fun xs a len en ↦ Eventually.of_forall fun j ↦
        (choice j).1.clear_enabled pos scale xs a len en) draw
  refine ⟨H, f ∘ w, hf.comp hw, same, fine, sums, ?_⟩
  intro ref ang
  have eq := tendsto_nhds_unique (pro.root_limit (Q.reference grow (fun j ↦ he (f j))) fixed)
    ((proj.root_limit (Q.reference hg he) hd).comp hf.tendsto_atTop)
  rw [← eq]
  exact test ang

end StatMech.Tiles.TorusStencil
