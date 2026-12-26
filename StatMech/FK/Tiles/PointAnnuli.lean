module

public import StatMech.FK.Tiles.DiamondEdges
public import StatMech.FK.Tiles.DiamondEmbedding
public import StatMech.FK.Tiles.DiamondIncident
public import StatMech.FK.Tiles.DiamondLift
public import StatMech.FK.Tiles.DiamondResidual
public import StatMech.FK.Tiles.DiamondRims
public import StatMech.FK.Tiles.ScreenWindow
public import StatMech.FK.Tiles.ScreenClosing
public import StatMech.FK.Tiles.ScreenCover
public import StatMech.FK.Tiles.LeafEvents

/-!
# A uniform point test from one square-lattice crossing estimate

The remaining probability hypothesis concerns only the standard induced
annulus. It does not depend on a torus period, a choice of cap, a mark
or a point. The missing-neighbor vertices on the two rims are wired
together in the law. This excludes the four inner corners. The crossing
uses only sampled edges and includes those corners.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.DiamondCover
open Diagram ThreeState.SquareBox Occupation Network LocalLaw.NetworkWindow

variable {M n r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M} {cap : Flag M → Flag M}
  {d C L : ℝ} {c : ℤ × ℤ}

/-- A uniform upper bound on actual crossings under fully wired FK. -/
def AnnulusBound (hd : 1 ≤ d) (C : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → C⁻¹ ≤ chance (law ((netOn (annulus n)).wireSet (boundary n)) hd)
    (fun A ↦ ¬ connectedRims n A)

/-- Every listed center gives a physical checker window. -/
theorem chart_window (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hz : c ∈ centers r (colour hD.even (v, 0))) :
    Window (D.network cap (checker hD.even 0)) (scale r)
      (chartPort D cap hD.even v c (scale r)) (chartBond v c (scale r)) := by
  obtain ⟨inj, ends⟩ := chart_embedding hr hD hv hc hz
  exact ⟨inj, chart_inj hr hD hz, ends, chart_inside hr hD hv hc hz⟩

/-- No change in the crossing constant after conditioning the two tested blocks. -/
theorem AnnulusBound.one {hd : 1 ≤ d} (h : AnnulusBound hd C) (hC : 1 ≤ C)
    {I : Finset (Tile M)} (near : ∀ t ∈ I, Near r v t)
    (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hz : c ∈ centers r (colour hD.even (v, 0))) :
    ScreenBound ((D.network cap (checker hD.even 0)).fkMass (fun _ ↦ d) (d ^ 2))
      I (siteBox r (.inr v))ᶜ
      (fun A ↦ ¬ connectedRims (scale r) (univ.filter fun e ↦ chartBond v c (scale r) e ∈ A)) C := by
  have w := chart_window hr hD hv hc hz
  exact screenBound_of_residual (fun _ ↦ zero_le_one.trans hd) (fun _ ↦ zero_le_one.trans hd)
    (fun _ _ ↦ rfl) (one_le_pow₀ hd) (connectedRims_mono _) (chart_disjoint_of_near near hr hD hz)
    (fun B hB _ ↦ w.residual B hB) (zero_lt_one.trans_le hC) (h _ (scale_bounds hr).1)

/-- The checker annuli can overlap. Positive association is used after fixing
the two tested blocks, including all exterior bonds. -/
theorem AnnulusBound.inner {hd : 1 ≤ d} (h : AnnulusBound hd C) (hC : 1 ≤ C)
    {I : Finset (Tile M)} (near : ∀ t ∈ I, Near r v t)
    (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap) :
    let G := D.network cap (checker hD.even 0)
    let O := (siteBox r (.inr v))ᶜ
    ScreenBound (G.fkMass (fun _ ↦ d) (d ^ 2)) I O (screened G I O) (C ^ 68) := by
  let event := fun (c : ℤ × ℤ) (A : Finset (Tile M)) ↦
    ¬ connectedRims (scale r) (univ.filter fun e ↦ chartBond v c (scale r) e ∈ A)
  refine ScreenBound.of_fk_cover _ _ _ (fun _ ↦ zero_le_one.trans hd) (one_le_pow₀ hd)
    event _ hC (card_centers_le r (colour hD.even (v, 0))) (fun c _ ↦ ?_)
    (fun _ hz ↦ h.one hC near hr hD hv hc hz) ?_
  · exact antitone_no_crossing (g := chartBond v c (scale r)) (R := univ) (connectedRims_mono _)
  intro A hA tests
  by_contra bad
  obtain ⟨z, hz, path⟩ := crossing_of_inner_link near hr hD hv hc hA bad
  exact tests z hz path.connected

/-- This is the distant-point case of the barrier test in `LeafEvents`.
The upper bound on the cost is independent of all geometric scales. -/
theorem AnnulusBound.point {hd : 1 ≤ d} (h : AnnulusBound hd C) (hC : 1 ≤ C)
    (hd' : d ≤ 2) (cost : max (3 ^ 276) (C ^ 68) ≤ exp L)
    (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap) :
    Barrier (D.network cap (checker hD.even 0)) (fun _ ↦ d) (d ^ 2)
      (D.siteSupport r (.inr v)) (siteBox r (.inr v))ᶜ (exp L) := by
  left
  let G := D.network cap (checker hD.even 0)
  have hw := G.fkMass_nonneg (fun _ ↦ d) (fun _ ↦ zero_le_one.trans hd)
    (zero_le_one.trans (one_le_pow₀ (n := 2) hd))
  rcases le_or_gt 36 r with hr | hr
  · exact (h.inner hC (pointFactor_near hD hv) hr hD hv hc).mono hw (exp_pos _).le (max_le_iff.mp cost).2 fun _ _ x ↦ x
  have tiny : #(pointSquare r v \ pointSquare (r - 1) v) ≤ 276 := by
    rw [point_ring_card hD.size hD.pos]
    omega
  have test := screenBound_of_blocker_card G (zero_le_one.trans hd) hd' (one_le_pow₀ (n := 2) hd)
    (point_ring_disjoint hD hv).symm tiny (fun _ _ ha ↦ point_screened_of_ring hD hv hc ha)
  exact test.mono hw (exp_pos _).le (max_le_iff.mp cost).1 fun _ _ x ↦ x

end StatMech.Tiles.DiamondCover
