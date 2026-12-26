module

public import StatMech.FK.Tiles.TipEnds
public import StatMech.FK.Tiles.TipPanel
public import StatMech.FK.Tiles.TipInterior
public import StatMech.FK.Tiles.TipFloor
public import StatMech.FK.Tiles.TipScreen
public import StatMech.FK.Tiles.BankAnnuli

/-!
# Both density comparisons at the physical slit tips

The two sectors at a tip are part of the original cap graph. The short
turns have only local incidence and every long turn meets one vertex.
A slit-annulus estimate therefore applies for all admissible cap completions.
The lower bound is uniform in the cutoff and passes to one joint switch law.
Identifying that law with a particular prescribed completion is a separate step.
-/

@[expose] public section
noncomputable section
open Real Finset Classical Filter MeasureTheory Topology
namespace StatMech.Tiles
open Diagram Occupation LocalLaw PlaneTrace

variable {M m r q : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {lam C c : ℝ} {f : Flag M}

namespace TipChart

/-- No additional assumption on the wiring away from the tip is needed. -/
theorem tip_model (hr : 8 ≤ r) (hD : D.Regular r) (hf : f ∈ D.tipEnds) (hc : D.Caps cap) :
    Model (D.network cap (checker hD.even 0)) f (BankChart.parity hD.even f) r
      (vertex D cap hD.even f) (hub D cap hD.even f) := by
  have pan := tip_panel hr hD hf
  have col := BankChart.colours hD.even f
  have inner := tip_interior hr hD hf hc pan col
  refine ⟨tip_ends hr hD hf hc pan col, ?_, fun p hp hy ↦ (inner p hp hy).2⟩
  intro p hp h
  by_cases hs : Split p.1
  · exact tip_floor hr hD hf hc pan col p hp hs (h.resolve_left (not_not.mpr hs))
  exact (inner p hp hs).1

/-- The physical upper comparison used for the joint tip price. -/
theorem SectorBound.tipCollars (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (h : SectorBound (TorusStencil.fugacity h₀ h₁) C) (hC : 1 ≤ C)
    (hr : 8 ≤ r) (hD : D.Regular r) (hc : D.Caps cap)
    (cost : (2 * cos lam) ^ (2 * m) * C ≤ exp c) :
    D.TipCollars lam c r m cap (checker hD.even 0) :=
  hD.tipCollars_of_barrier h₀ h₁
    (fun _ hf ↦ h.screen hC hr le_rfl hD (tip_model hr hD hf hc)) cost

end TipChart

namespace Diagram

/-- The original lower comparison at a tip, with a cutoff chosen before the volume. -/
theorem tip_traceLower (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C)
    (h : TipChart.SectorBound (TorusStencil.fugacity h₀ h₁) C)
    (hr : 8 ≤ r) (hq : q ≤ r) (hD : D.Regular r) (hc : D.Caps cap)
    (slits : D.FiniteSlits) (size : 2 + D.tipEnds.card + #{g | D.Mark g} / 2 ≤ m)
    (hf : f ∈ D.tipEnds) :
    TraceLower (D.capMean lam cap) (cutoffBox q (.inl f.1)) (pointBox r f.1)
      (((2 * cos lam) ^ m) ^ 3 * C) := by
  have nc := zero_le_one.trans hC
  exact (slit_reference hD hc slits size).traceLower h₀ h₁ nc
    (traceLower_of_barrier h₀ h₁ (cutoff_inside hD.pos hq f.1) nc
      (h.screen hC hr hq hD (TipChart.tip_model hr hD hf hc)))

private theorem raise_price {I R : Finset (Tile M)} {a b : ℝ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (h : TraceLower (D.capMean lam cap) I R a)
    (le : a ≤ b) : TraceLower (D.capMean lam cap) I R b := by
  intro η ξ
  refine (h η ξ).trans (mul_le_mul_of_nonneg_right le ?_)
  exact D.capMean_nonneg h₀ h₁ cap fun _ ↦ ite_nonneg zero_le_one le_rfl

/-- One uniform allowance for the two kinds of root sites. -/
def densityCost (lam : ℝ) (m : ℕ) (bulk sector : ℝ) : ℝ :=
  log (((2 * cos lam) ^ m) ^ 3 * max (bulk ^ 68) sector)

/-- A single finite reading, one limit law and one price for the density field of
the root estimate. Each site can use its own cutoff within the common radius. -/
theorem LowerDensity.root_of_cap_boxes {α : Type*} {l : Filter α} [l.NeBot]
    {ν : Measure Plane} [IsProbabilityMeasure ν] {U : Finset (ℤ × ℤ)} {N : α → ℕ}
    [∀ j, NeZero (N j)] {E : ∀ j, Diagram (N j)} {caps : ∀ j, Flag (N j) → Flag (N j)}
    {b : ℕ} {cut : Tile M ⊕ Flag M → ℕ}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (a : CollarCrossings (2 * cos lam))
    (hC : 1 ≤ C) (sec : TipChart.SectorBound a.lo C)
    (hr : 36 ≤ r) (hu : U ⊆ box b) (hM : 2 * (b + r) < M) (grows : Tendsto N l atTop)
    (hP : Converges l N (fun j ↦ (E j).capMean lam (caps j)) (fun h ↦ ∫ ω, h ω ∂ν))
    (vol : ∀ᶠ j in l, (E j).Regular r ∧ (E j).Caps (caps j) ∧ (E j).FiniteSlits ∧
      2 + (E j).tipEnds.card + #{g | (E j).Mark g} / 2 ≤ m)
    (sites : ∀ i ∈ D.rootSites, cut i ≤ r ∧ ∃ z ∈ box b, rootCenter i = tile M z ∧
      ∀ᶠ j in l, (E j).Point (tile (N j) z) ∨ ∃ f ∈ (E j).tipEnds, f.1 = tile (N j) z) :
    ∀ i ∈ D.rootSites, LowerDensity (switchMarginal ν (cutoffReading M U)) (cutoffBox (cut i) i)
      (pointBox r (rootCenter i)) (densityCost lam m a.bulk C) := by
  intro i hi
  obtain ⟨hq, z, hz, he, located⟩ := sites i hi
  have hd := zero_lt_one.trans_le a.lo
  have nc := zero_lt_one.trans_le hC
  let W := ((2 * cos lam) ^ m) ^ 3
  have hw : 0 < W := by unfold W; positivity
  refine LowerDensity.of_cap_boxes (C := fun _ ↦ W * max (a.bulk ^ 68) C)
    hu hz he (by omega) grows hP ?_ ?_
  · unfold densityCost
    rw [exp_log (mul_pos hw (lt_max_of_lt_right nc))]
    exact tendsto_const_nhds
  filter_upwards [vol, located] with j hj site
  obtain ⟨reg, caps', slits, size⟩ := hj
  rcases site with point | ⟨f, hf, eq⟩
  · exact raise_price h₀ h₁
      (point_traceLower h₀ h₁ a.bulk_one a.annulus hr hq reg caps' slits size point)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hw.le)
  rw [← eq]
  exact raise_price h₀ h₁
    (tip_traceLower h₀ h₁ hC sec (by omega) hq reg caps' slits size hf)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hw.le)

end Diagram
end StatMech.Tiles
