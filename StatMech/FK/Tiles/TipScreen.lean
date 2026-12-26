module

public import StatMech.FK.Tiles.TipCrop
public import StatMech.FK.Tiles.TipEscape
public import StatMech.FK.Tiles.TipWindow
public import StatMech.FK.Tiles.TipSupport

/-!
# Comparing FK occupations around a slit tip

There is one crossing test per parity and radius. It is independent of the period,
the remote wiring and the length of the slit. Only the mass identifies the boundary
vertices of the annulus. The path test on the sector graph never uses a wire.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.TipChart
open Diagram DiamondCover Occupation Network LocalLaw.NetworkWindow

variable {M r q : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {d C : ℝ} {f : Flag M}

/-- The square annulus cut on its negative horizontal radius. -/
def SectorBound (hd : 1 ≤ d) (C : ℝ) : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∀ b : ZMod 2,
    C⁻¹ ≤ chance (law ((net r b).wireSet (boundary r b)) hd) (fun A ↦ ¬ crosses r b A)

private theorem separate (hr : 8 ≤ r) (hM : 16 * r ≤ M) (b : ZMod 2)
    {I : Finset (Tile M)} (near : ∀ e ∈ I, Near r f.1 e) :
    Disjoint (I ∪ (pointBox r f.1)ᶜ) (univ.image (fun e : Bond r b ↦ place f e.val)) := by
  refine disjoint_left.mpr fun e he him ↦ ?_
  obtain ⟨a, -, rfl⟩ := mem_image.mp him
  have ha := bond_strip a
  rcases mem_union.mp he with hs | ho
  · obtain ⟨t, ht, eq, hw, -⟩ := start_strip (f := f) hr b (near _ hs)
    simp only [Strip, abs_lt] at ht ha
    have et := place_inj eq (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    rw [← et] at hw
    have := (mem_band.mp a.property.1).2
    omega
  exact mem_compl.mp ho (strip_mem_pointBox ha)

/-- Apply the same window to any cutoff inside the small box. -/
theorem SectorBound.screen {hd : 1 ≤ d} (h : SectorBound hd C) (hC : 1 ≤ C)
    (hr : 8 ≤ r) (hq : q ≤ r) (hD : D.Regular r)
    (w : Model (D.network cap (checker hD.even 0)) f (BankChart.parity hD.even f) r
      (vertex D cap hD.even f) (hub D cap hD.even f)) :
    Barrier (D.network cap (checker hD.even 0)) (fun _ ↦ d) (d ^ 2)
      (cutoffBox q (.inl f.1)) (pointBox r f.1)ᶜ C := by
  let b := BankChart.parity hD.even f
  let G := D.network cap (checker hD.even 0)
  let g := fun e : Bond r b ↦ place f e.val
  let I := cutoffBox q (.inl f.1)
  have near : ∀ e ∈ I, Near r f.1 e := by
    intro e he
    obtain ⟨i, j, hi, hj, eq⟩ := (mem_filter.mp he).2
    exact ⟨i, j, by omega, by omega, eq⟩
  have one : ScreenBound (G.fkMass (fun _ ↦ d) (d ^ 2)) I (pointBox r f.1)ᶜ
      (fun A ↦ ¬ crosses r b (univ.filter fun e ↦ g e ∈ A)) C :=
    screenBound_of_residual (fun _ ↦ zero_le_one.trans hd) (fun _ ↦ zero_le_one.trans hd)
      (fun _ _ ↦ rfl) (one_le_pow₀ hd) (crosses_mono r b) (separate (f := f) hr hD.size b near)
      (fun B hB _ ↦ w.residual hr hD.size B hB) (zero_lt_one.trans_le hC) (h r hr b)
  refine .inr ⟨hub D cap hD.even f, one.mono
    (G.fkMass_nonneg _ (fun _ ↦ zero_le_one.trans hd) (sq_nonneg d))
    (zero_le_one.trans hC) le_rfl ?_⟩
  intro A ha ok
  by_contra bad
  exact ok ((w.escape hr near ha bad).crosses hr)

end StatMech.Tiles.TipChart
