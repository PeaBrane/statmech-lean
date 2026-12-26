module

public import StatMech.FK.Tiles.CapCompact
public import StatMech.FK.Tiles.ScheduledData

/-!
# A joint reading of all cutoff insertions

Choose one local limit at fixed mesh. Project it onto a full square containing
each cutoff, so the filler in the reading cannot enter any factor. The same
law is used for the individual averages and the tilted product. This does not
select the physical completion or determine its surface normalization.
-/

@[expose] public section
noncomputable section
open Real Filter Finset MeasureTheory Classical Topology
namespace StatMech.Tiles
open LocalLaw PlaneTrace Diagram

namespace Diagram

variable {M r b m : ℕ} [NeZero M] {lam C : ℝ} {D : Diagram M}
  {q : Tile M ⊕ Flag M → ℕ}

/-- One law and a square on which each original cutoff can be read faithfully. -/
structure RootWindow (D : Diagram M) (q : Tile M ⊕ Flag M → ℕ) (b r : ℕ) (c : ℝ)
    (ν : Measure Plane) [IsProbabilityMeasure ν] : Prop where
  small : ∀ i ∈ D.rootSites, q i ≤ r
  full : ∀ i ∈ D.rootSites, ∀ t ∈ cutoffBox (q i) i,
    ∃ z ∈ box (b + r), tile M z = t ∧ ∀ ω, cutoffReading M (box (b + r)) ω t = ω z
  density : ∀ i ∈ D.rootSites,
    LowerDensity (switchMarginal ν (cutoffReading M (box (b + r)))) (cutoffBox (q i) i)
      (pointBox r (rootCenter i)) c

/-- Thus the entire product is unchanged by any choice of unused switches. -/
theorem RootWindow.tilt {c : ℝ} {ν : Measure Plane} [IsProbabilityMeasure ν]
    (w : D.RootWindow q b r c ν) (lam : ℝ) (ω : Plane) (τ : Tile M → Bool)
    (agrees : ∀ z ∈ box (b + r), τ (tile M z) = ω z) :
    D.cutoffTilt lam q τ = D.cutoffTilt lam q (cutoffReading M (box (b + r)) ω) := by
  apply D.cutoffTilt_local
  intro t ht
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp ht
  obtain ⟨z, hz, rfl, eq⟩ := w.full i hi t h
  exact (agrees z hz).trans (eq ω).symm

/-- The torus periods need not be the periods in the angular argument.
This extraction is for the original positive law and is made only once. -/
theorem root_window_subsequence {N : ℕ → ℕ} [∀ j, NeZero (N j)] {E : ∀ j, Diagram (N j)}
    {caps : ∀ j, Flag (N j) → Flag (N j)}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (a : CollarCrossings (2 * cos lam))
    (hC : 1 ≤ C) (sec : TipChart.SectorBound a.lo C)
    (hr : 36 ≤ r) (hM : 2 * (b + 2 * r) < M) (grows : Tendsto N atTop atTop)
    (vol : ∀ᶠ j in atTop, (E j).Regular r ∧ (E j).Caps (caps j) ∧ (E j).FiniteSlits ∧
      2 + (E j).tipEnds.card + #{g | (E j).Mark g} / 2 ≤ m)
    (sites : ∀ i ∈ D.rootSites, q i ≤ r ∧ ∃ z ∈ box b, rootCenter i = tile M z ∧
      ∀ᶠ j in atTop, (E j).Point (tile (N j) z) ∨ ∃ f ∈ (E j).tipEnds, f.1 = tile (N j) z) :
    ∃ (f : ℕ → ℕ) (_ : StrictMono f) (ν : ProbabilityMeasure Plane),
      Converges atTop (fun j ↦ N (f j)) (fun j ↦ (E (f j)).capMean lam (caps (f j)))
        (fun h ↦ ∫ ω, h ω ∂(ν : Measure Plane)) ∧
      D.RootWindow q b r (densityCost lam m a.bulk C) (ν : Measure Plane) := by
  obtain ⟨f, inc, ν, lim⟩ := cap_subsequence E caps h₀ h₁
  refine ⟨f, inc, ν, lim, fun i hi ↦ (sites i hi).1, ?_, ?_⟩
  · intro i hi t ht
    obtain ⟨hq, z, hz, he, _⟩ := sites i hi
    obtain ⟨u, v, hu, hv, eq⟩ := (mem_filter.mp ht).2
    have inside : (z.1 + u, z.2 + v) ∈ box (b + r) := by
      simp only [box, mem_product, mem_Icc] at hz ⊢
      rw [abs_le] at hu hv
      omega
    have same : tile M (z.1 + u, z.2 + v) = t := by
      rw [eq, he]
      simp only [tile, move, Int.cast_add]
    refine ⟨_, inside, same, fun ω ↦ ?_⟩
    rw [← same]
    exact cutoffReading_apply (Subset.refl _) (by omega) ω inside
  refine LowerDensity.root_of_cap_boxes (E := fun j ↦ E (f j)) (caps := fun j ↦ caps (f j))
    h₀ h₁ a hC sec hr (Subset.refl _) (by omega) (grows.comp inc.tendsto_atTop) lim
    (inc.tendsto_atTop.eventually vol) ?_
  intro i hi
  obtain ⟨hq, z, hz, he, loc⟩ := sites i hi
  refine ⟨hq, z, ?_, he, inc.tendsto_atTop.eventually loc⟩
  simp only [box, mem_product, mem_Icc] at hz ⊢
  omega

end Diagram

namespace TorusStencil

variable {lam c₀ C A K Z c loss : ℝ} {n k r j b : ℕ}
  {u v : ChargeList lam} {P : Pattern lam c₀} {X : TestRange} {Y : TestCosts}
  {t : TorusStencil} {B : FeatureCosts} {T R : Flag t.M → ℝ}
  {W : Finset (WallInterval t.M)} {ν : Measure Plane} [IsProbabilityMeasure ν]
  {q : Tile t.M ⊕ Flag t.M → ℕ}

/-- With the joint reading fixed, it remains to compare the individual prices
and surface factor to the same normalization used for the stencil. -/
def RootEvents.of_window (g : t.RootRoutes lam u v r j k W)
    (h₀ : 0 < lam) (hr : 36 ≤ r) (w : t.D.RootWindow q b r c ν)
    (size : 2 * W.card ≤ X.sites) (cost : loss + c ≤ Y.collar)
    (point : ∀ i, B.F lam n (lam * g.route.weight i) ≤
      (∫ ω, t.D.cutoffFactor lam (q (.inl (g.route.point i))) (.inl (g.route.point i))
        (cutoffReading t.M (box (b + r)) ω) ∂ν) * exp loss)
    (tip : ∀ z ∈ t.D.tipEnds, exp (T z) ≤
      (∫ ω, t.D.cutoffFactor lam (q (.inr z)) (.inr z) (cutoffReading t.M (box (b + r)) ω) ∂ν)
        * exp loss)
    (surface : (∏ z ∈ W, exp (R (z.tip (z.initialBank t.D)))) ≤ Z * exp Y.surface) :
    RootEvents g B T R n X Y Z ν (cutoffReading t.M (box (b + r))) q (fun _ ↦ r) where
  measurable := measurable_cutoffReading _ _
  apart := fun _ hi l hl ne ↦ g.polygon.cutoff_apart h₀ hi hl ne le_rfl
    ((w.small l hl).trans_lt (by omega))
  size := size
  c := c
  loss := loss
  cost := cost
  density := w.density
  point := point
  tip := tip
  surface := surface

end TorusStencil
end StatMech.Tiles
