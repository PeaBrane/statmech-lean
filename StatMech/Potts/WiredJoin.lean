module

public import StatMech.Potts.OuterCover

/-!
# Joining arms across wired cuts

Every vertex on the outer boundary of a wired cut lies in its anchor's open cluster.
This joins two arms exiting the same cut. An arm crossing two locally wired cuts
also joins their boundaries inside the allowed band of bonds.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Network.WiredCut.Wired

variable {V E : Type*} {G : Network V E} {C : G.WiredCut} {A : Finset E} {x y z : V}

/-- The edge witnessing boundary membership need not itself be open. -/
theorem fringe_linked_outside (hw : C.Wired A) (hz : z ∈ G.fringe C.inside) :
    G.Linked (A \ C.edges) z C.anchor := by
  obtain ⟨e, hz, ⟨hs, rfl⟩ | ⟨ht, rfl⟩⟩ := hz
  · exact (hw e (byContradiction fun hn ↦ (C.exterior e hn).1 hs)).2 hz
  exact (hw e (byContradiction fun hn ↦ (C.exterior e hn).2 ht)).1 hz

theorem fringe_linked (hw : C.Wired A) (hz : z ∈ G.fringe C.inside) :
    G.Linked A z C.anchor :=
  G.linked_mono _ sdiff_subset (hw.fringe_linked_outside hz)

/-- Every open connection exiting the cut meets the anchor's cluster. -/
theorem crossing_anchor (hw : C.Wired A) (hx : x ∈ C.inside) (hy : y ∉ C.inside)
    (hxy : G.Linked A x y) : G.Linked A x C.anchor := by
  obtain ⟨z, hz, hxz, _⟩ := G.meets_fringe hx hy hxy
  exact Eq.trans hxz (hw.fringe_linked hz)

end StatMech.Network.WiredCut.Wired

namespace StatMech.ThreeState.SquareBox.Increasing
open Network SpinExhaustion

variable {m : ℕ} {u v R : ℝ} {A : Finset (Edge m)}

/-- The point arm and the disc arm can exit at different boundary vertices. -/
theorem wired_join (C : (net m).WiredCut) (hw : C.Wired A) (hu : 0 < u)
    (hi : disc u m ⊆ C.inside) (ho : C.inside ⊆ disc v m) (hr : v ≤ R)
    (hp : (point v).atBox m A) (hc : (cross u R).atBox m A) : (point R).atBox m A := by
  obtain ⟨z, hz, hl⟩ := (point_box v A).mp hp
  have hz' : z ∉ C.inside := fun h ↦ not_lt.mpr hz (ho h)
  apply (point_box R A).mpr
  -- If the first arm stops short of R, its endpoint certifies separation of the radii.
  by_cases hR : R ≤ ‖squarePoint 0 z.val‖
  · exact ⟨z, hR, hl⟩
  have huR : u ≤ R := (le_of_not_gt fun h ↦ hz' (hi h)).trans (lt_of_not_ge hR).le
  obtain ⟨x, hx, y, hy, hxy⟩ := (outer_cross_box huR A).mp hc
  have hzero : armOrigin m ∈ disc u m := by simpa [disc, armOrigin, squarePoint] using hu
  have h₁ := hw.crossing_anchor (hi hzero) hz' hl
  have h₂ := hw.crossing_anchor (hi hx) (fun h ↦ hy (lt_of_lt_of_le (ho h) hr)) hxy
  exact ⟨y, le_of_not_gt hy, Eq.trans h₁ (Eq.trans (Eq.symm h₂) hxy)⟩

/-- A single local arm between the two cuts connects their entire outer boundaries. -/
theorem joinedBands_of_wired (C D : (net m).WiredCut)
    (hi : disc u m ⊆ C.inside) (ho : C.inside ⊆ disc v m)
    (hi' : disc (2*v) m ⊆ D.inside) (ho' : D.inside ⊆ disc (4*v) m)
    (hw : C.Wired (A \ beyond (4*v) m)) (hw' : D.Wired (A \ beyond (4*v) m))
    (hc : WiredCut.Arm (net m) C.inside D.insideᶜ (A \ beyond (4*v) m)) :
    joinedBands u v m A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hv : 0 ≤ v := (norm_nonneg _).trans (le_of_lt (ho hx))
  have hv' : v ≤ 2*v := by rw [two_mul]; exact le_add_of_nonneg_right hv
  have hcd : C.inside ⊆ D.inside := fun _ ht ↦ hi' (lt_of_lt_of_le (ho ht) hv')
  have h₁ := hw.crossing_anchor hx (fun h ↦ hy (hcd h)) hxy
  have h₂ := hw'.crossing_anchor (hcd hx) hy hxy
  refine ⟨C.inside, D.inside, hi, ho, hi', ho', ?_⟩
  intro z hz w hwz
  exact Eq.trans (hw.fringe_linked hz)
    (Eq.trans (Eq.symm h₁) (Eq.trans h₂ (Eq.symm (hw'.fringe_linked hwz))))

end StatMech.ThreeState.SquareBox.Increasing
