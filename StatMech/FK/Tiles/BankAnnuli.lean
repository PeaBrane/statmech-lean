module

public import StatMech.FK.Tiles.BankPanel
public import StatMech.FK.Tiles.BankEndpoints
public import StatMech.FK.Tiles.BankInterior
public import StatMech.FK.Tiles.BankFloor
public import StatMech.FK.Tiles.BankPair
public import StatMech.FK.Tiles.FloorIncidence
public import StatMech.FK.Tiles.BankRange
public import StatMech.FK.Tiles.BankEscape
public import StatMech.FK.Tiles.BankCrop
public import StatMech.FK.Tiles.BankWindow
public import StatMech.FK.Tiles.PointAnnuli

/-!
# One crossing test at a marked bank

A cap can connect the two prescribed sets through one long vertex.
Detach that vertex only while testing the path. In particular the mass
on the left and right of the probability comparison is the original
mass, even when both banks use the same wire.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles
open Occupation Network LocalLaw.NetworkWindow

variable {M r : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {d C L : ℝ} {f : Flag M}

namespace BankChart
open Diagram

/-- Wire all floor and rim vertices into a single block for the law.
For the crossing itself use the sampled bonds in the induced half-annulus. -/
def HalfBound (hd : 1 ≤ d) (C : ℝ) : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∀ b : ZMod 2,
    C⁻¹ ≤ chance (law ((net r b).wireSet (boundary r b)) hd) (fun A ↦ ¬ crosses r b A)

/-- The actual two orientations and all cap completions have the same chart. -/
theorem mark_model (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) (hc : D.Caps cap) :
    Model (D.network cap (checker hD.even 0)) f (parity hD.even f) r
      (vertex D cap hD.even f) (hub D cap hD.even f) := by
  have pan := mark_panel hr hD hf
  have col := colours hD.even f
  have fc := floor_colour hD.even f
  have floor := mark_floor hr hD hf hc (floor_step hD hc pan fc) (floor_short hD hc pan fc)
  have inner := mark_interior hr hD hf hc pan col
  refine ⟨mark_ends hD hc pan col, ?_, fun p hp hy ↦ (inner p hp hy).2⟩
  intro p hp h
  rcases hp.2.1.eq_or_lt with hy | hy
  · exact floor.incident hp hy.symm (h.resolve_left hy.symm.not_gt)
  exact (inner p hp hy).1

/-- The cost for the physical bank does not grow with the length of the slit. -/
theorem HalfBound.mark {hd : 1 ≤ d} (h : HalfBound hd C) (hC : 1 ≤ C)
    (cost : C ≤ exp L) (hr : 8 ≤ r) (hD : D.Regular r) (hf : D.Mark f) (hc : D.Caps cap) :
    Barrier (D.network cap (checker hD.even 0)) (fun _ ↦ d) (d ^ 2)
      (D.siteSupport r (.inl f)) (siteBox r (.inl f))ᶜ (exp L) := by
  let b := parity hD.even f
  let G := D.network cap (checker hD.even 0)
  let g := fun e : Bond r b ↦ place f e.val
  have w := mark_model hr hD hf hc
  have one : ScreenBound (G.fkMass (fun _ ↦ d) (d ^ 2)) (D.siteSupport r (.inl f))
      (siteBox r (.inl f))ᶜ (fun A ↦ ¬ crosses r b (univ.filter fun e ↦ g e ∈ A)) C :=
    screenBound_of_residual (fun _ ↦ zero_le_one.trans hd) (fun _ ↦ zero_le_one.trans hd)
      (fun _ _ ↦ rfl) (one_le_pow₀ hd) (crosses_mono r b) (bank_disjoint hr hD hf b)
      (fun B hB _ ↦ w.residual hr hD.size B hB) (zero_lt_one.trans_le hC) (h r hr b)
  refine .inr ⟨hub D cap hD.even f, one.mono
    (G.fkMass_nonneg _ (fun _ ↦ zero_le_one.trans hd) (sq_nonneg d)) (exp_pos _).le cost ?_⟩
  intro A ha ok
  by_contra bad
  exact ok ((w.escape hr (fun _ he ↦ start_strip hD hf b he) ha bad).crosses hr)

end BankChart

namespace Diagram

/-- Two crossing inequalities on ordinary lattice graphs. Neither hypothesis
quantifies over marked diagrams, caps, charges, periods or cut schedules. -/
structure CollarCrossings (d : ℝ) where
  lo : 1 ≤ d
  hi : d ≤ 2
  bulk : ℝ
  wall : ℝ
  bulk_one : 1 ≤ bulk
  wall_one : 1 ≤ wall
  annulus : DiamondCover.AnnulusBound lo bulk
  half : BankChart.HalfBound lo wall

/-- A uniform logarithmic allowance for every site. -/
def CollarCrossings.cost (a : CollarCrossings d) : ℝ :=
  log (max a.wall (max (3 ^ 276) (a.bulk ^ 68)))

theorem CollarCrossings.barrier (a : CollarCrossings d) (hL : a.cost ≤ L) (hr : 8 ≤ r)
    (hD : D.Regular r) (hc : D.Caps cap) :
    ∀ i ∈ D.sites, Barrier (D.network cap (checker hD.even 0)) (fun _ ↦ d) (d ^ 2)
      (D.siteSupport r i) (siteBox r i)ᶜ (exp L) := by
  have pos := zero_lt_one.trans_le a.wall_one
  obtain ⟨hw, hb⟩ := max_le_iff.mp ((log_le_iff_le_exp (lt_of_lt_of_le pos (le_max_left _ _))).mp hL)
  rintro (f | v) hi
  · exact a.half.mark a.wall_one hw hr hD (by simpa [sites] using hi) hc
  · exact a.annulus.point a.bulk_one a.hi hb hD (by simpa [sites] using hi) hc

/-- The exact upper trace comparison in the leaf tests, simultaneously at all sites. -/
theorem CollarCrossings.collar {lam : ℝ} (a : CollarCrossings (2 * cos lam))
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hL : a.cost ≤ L) (hr : 8 ≤ r)
    (hD : D.Regular r) (hc : D.Caps cap) :
    ∀ i ∈ D.sites, D.TraceBound lam cap (checker hD.even 0) (siteBox r i)ᶜ
      (D.siteFactor lam r i) (exp L * D.bondMean lam cap (checker hD.even 0)
        (D.siteFactor lam r i)) :=
  hD.collar_of_screen h₀ h₁ fun i hi ↦ (a.barrier hL hr hD hc i hi).split

end Diagram
end StatMech.Tiles
