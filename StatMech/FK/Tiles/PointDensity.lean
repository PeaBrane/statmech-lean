module

public import StatMech.FK.Tiles.BondDensity
public import StatMech.FK.Tiles.TraceDensityLimit
public import StatMech.FK.Tiles.PointAnnuli
public import StatMech.FK.Tiles.SlitComparison

/-!
# Lower density at a point of the original slit law

The same annulus test used for the upper estimate gives a lower estimate for all
cutoff patterns simultaneously. At a fixed mesh the collar radius stays fixed
as the torus grows. No denominator or angular limit is used here.
-/

@[expose] public section
noncomputable section
open Real Finset Classical Filter MeasureTheory Topology
namespace StatMech.Tiles.Diagram
open Occupation LocalLaw PlaneTrace

variable {M r q m : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {lam C : ℝ} {v : Tile M}

/-- Small cutoffs are disjoint from the exterior used for the annulus comparison. -/
theorem cutoff_inside (hr : 1 ≤ r) (hq : q ≤ r) (v : Tile M) :
    Disjoint (cutoffBox q (.inl v)) (pointBox r v)ᶜ := by
  refine disjoint_left.mpr fun u hu h ↦ mem_compl.mp h (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  obtain ⟨a, b, ha, hb, e⟩ := (mem_filter.mp hu).2
  exact ⟨a, b, by omega, by omega, e⟩

/-- Uniform comparison of the joint pattern with the product of both marginals.
The exponent bound accounts for all slits, even those outside the point collar. -/
theorem point_traceLower (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (crossing : DiamondCover.AnnulusBound (TorusStencil.fugacity h₀ h₁) C)
    (hr : 36 ≤ r) (hq : q ≤ r) (hD : D.Regular r) (hc : D.Caps cap)
    (slits : D.FiniteSlits) (size : 2 + D.tipEnds.card + #{f | D.Mark f} / 2 ≤ m)
    (point : D.Point v) :
    TraceLower (D.capMean lam cap) (cutoffBox q (.inl v)) (pointBox r v)
      (((2 * cos lam) ^ m) ^ 3 * C ^ 68) := by
  have nonneg := pow_nonneg (zero_le_one.trans hC) 68
  apply (slit_reference hD hc slits size).traceLower h₀ h₁ nonneg
  apply traceLower_of_barrier h₀ h₁ (cutoff_inside (by omega) hq v) nonneg
  refine .inl (crossing.inner hC ?_ hr hD point hc)
  intro u hu
  obtain ⟨a, b, ha, hb, e⟩ := (mem_filter.mp hu).2
  exact ⟨a, b, by omega, by omega, e⟩

/-- Any local limit of these original cap measures has the required point density.
The choice of limit need not be unique for this implication. -/
theorem LowerDensity.point_of_cap_boxes {α : Type*} {l : Filter α} [l.NeBot]
    {ν : Measure Plane} [IsProbabilityMeasure ν] {U : Finset (ℤ × ℤ)} {N : α → ℕ}
    [∀ j, NeZero (N j)] {D : ∀ j, Diagram (N j)} {cap : ∀ j, Flag (N j) → Flag (N j)}
    {b : ℕ} {z : ℤ × ℤ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (crossing : DiamondCover.AnnulusBound (TorusStencil.fugacity h₀ h₁) C)
    (hr : 36 ≤ r) (hq : q ≤ r) (hu : U ⊆ box b) (hz : z ∈ box b)
    (hM : 2 * (b + q) < M) (grows : Tendsto N l atTop)
    (hP : Converges l N (fun j ↦ (D j).capMean lam (cap j)) (fun f ↦ ∫ ω, f ω ∂ν))
    (physical : ∀ᶠ j in l, (D j).Regular r ∧ (D j).Caps (cap j) ∧ (D j).FiniteSlits ∧
      2 + (D j).tipEnds.card + #{f | (D j).Mark f} / 2 ≤ m ∧ (D j).Point (tile (N j) z)) :
    LowerDensity (switchMarginal ν (cutoffReading M U)) (cutoffBox q (.inl (tile M z)))
      (pointBox r (tile M z)) (log (((2 * cos lam) ^ m) ^ 3 * C ^ 68)) := by
  have hp := zero_lt_one.trans_le (TorusStencil.fugacity h₀ h₁)
  refine LowerDensity.of_cap_boxes (i := .inl (tile M z))
    (C := fun _ ↦ ((2 * cos lam) ^ m) ^ 3 * C ^ 68) hu hz rfl hM grows hP ?_ ?_
  · rw [exp_log (by positivity)]
    exact tendsto_const_nhds
  filter_upwards [physical] with j hj
  exact point_traceLower h₀ h₁ hC crossing hr hq hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2

end StatMech.Tiles.Diagram
