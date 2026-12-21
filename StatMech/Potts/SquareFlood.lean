module

public import StatMech.FK.ExteriorSeeds
public import StatMech.FK.FaceLayer
public import StatMech.FK.FloodCut
public import StatMech.Potts.StoppedComparison
public import StatMech.Potts.FloodBands
import StatMech.Potts.FloodCylinders

/-! Two applications of the same adaptive square exploration. A stop between
v and 2v compares the local laws. A stop beyond 4v provides the two ordered
traces, using the same rule and revealed edges for both distant targets. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Network Reveal

variable {m r : ℕ} {u v R a : ℝ}

/-- Protect every face meeting the open disc, starting in all faces outside the square. -/
abbrev squareFlood (v : ℝ) (r m : ℕ) :=
  tree (dualNet m) (exteriorSeeds r m) (protectedFaces v m)

abbrev squareRule (r m : ℕ) : CutRule m :=
  fun H ↦ floodCut (faceAt m (0, 0)) (visited (dualNet m) (exteriorSeeds r m) H)

/-- The two faces of each interior bond are unvisited. The wired interface
can depend on the observations and need not be a fixed polygon. -/
theorem squareFlood_geometry (hv : 0 < v) (hR : 0 < R) (hr : 2 * (r : ℝ)^2 ≤ R^2)
    (L : Finset (Edge m))
    (hd : Disjoint (reach (dualNet m) (exteriorSeeds r m) L) (protectedFaces v m)) :
    let B := reach (dualNet m) (exteriorSeeds r m) L
    let C := floodCut (faceAt m (0, 0)) B
    disc v m ⊆ C.inside ∧ C.inside ⊆ disc R m ∧
      (∀ e ∈ C.edges, (dualNet m).src e ∉ B ∧ (dualNet m).dst e ∉ B) ∧
      C.Wired (interface (dualNet m) B) ∧ Disjoint C.edges (beyond R m) := by
  let B := reach (dualNet m) (exteriorSeeds r m) L
  let p := faceAt m (0, 0)
  let U := (dualNet m).hole B p
  have sub : exteriorSeeds r m ⊆ B := subset_reach _ _ _
  have ho := origin_mem_protectedFaces m hv
  have hp : p ∉ B := Set.disjoint_right.mp hd ho
  obtain ⟨he, hi, hw⟩ := floodCut_spec (sub (none_mem_exteriorSeeds r m))
    (reach_connected _ _ L (exteriorSeeds_connected r m)) hp
  have hpU : protectedFaces v m ⊆ U :=
    (dualNet m).subset_hole B p ho hd.symm (protectedFaces_connected v m)
  have out := (dualNet m).hole_subset_compl B p hp
  have hs : Disjoint U (exteriorSeeds r m) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ out hx (sub hy)
  refine ⟨?_, ?_, ?_, hw, ?_⟩
  · rw [hi]
    exact fun _ hx ↦ starFull_iff_subset.mpr ((starFull_iff_subset.mp
      (starFull_protectedFaces hx)).trans hpU)
  · rw [hi]
    exact disc_of_avoids_seeds_sq hs hR hr
  · intro e h
    rw [he] at h
    exact ⟨out (mem_starInside.mp h).1, out (mem_starInside.mp h).2⟩
  rw [he]
  exact starInside_disjoint_beyond_sq hs hR hr

theorem squareFlood_cut {A : Finset (Edge m)} (hv : 0 < v) (hR : 0 < R)
    (hr : 2 * (r : ℝ)^2 ≤ R^2) (ha : (squareFlood v r m).success A) :
    ∃ C : (net m).WiredCut, disc v m ⊆ C.inside ∧ C.inside ⊆ disc R m ∧ C.Wired A := by
  let _ : DecidableEq (Edge m) := Classical.typeDecidableEq _
  have hd := (success_iff (dualNet m) (exteriorSeeds r m) (protectedFaces v m) A).mp ha
  have h := squareFlood_geometry hv hR hr _ hd
  refine ⟨_, h.1, h.2.1, WiredCut.wired_of_exterior_subset h.2.2.2.1 ?_⟩
  intro e he _
  have hc := (mem_filter.mp he).2
  by_contra hn
  exact Across.not_closed _ _ hc (mem_sdiff.mpr ⟨mem_univ _, hn⟩)

theorem squareFlood_middle (B : Band m v) (hr : 2 * (r : ℝ)^2 ≤ (2*v)^2) :
    B.MiddleCuts (squareFlood v r m) := by
  intro H hg _
  obtain ⟨L, hd, hh⟩ := good_splice (dualNet m) (exteriorSeeds r m)
    (protectedFaces v m) (G := net m) hg
  have geom := squareFlood_geometry (R := 2*v) B.pos (by linarith [B.pos]) hr L hd
  let C := floodCut (faceAt m (0, 0)) (reach (dualNet m) (exteriorSeeds r m) L)
  refine ⟨C, geom.1, fun e h ↦ mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_right.mp geom.2.2.2.2 h⟩, ?_⟩
  intro A ha
  obtain ⟨hm, hx⟩ := hh C geom.2.2.1 A ha
  exact ⟨WiredCut.wired_of_exterior_subset geom.2.2.2.1 (fun _ h _ ↦ hm h), hx⟩

theorem squareFlood_traces (L : LocalGluing m u v a) (hj : L.JoinsBands)
    (hR : 4*v ≤ R) (hr : 2 * (r : ℝ)^2 ≤ R^2) :
    Traces u v (squareRule r m) L.failure (squareFlood (4*v) r m)
      (fun _ ↦ True) ((cross u R).atBox m) := by
  have hv := L.pos
  refine flood_traces (dualNet m) (exteriorSeeds r m) (protectedFaces (4*v) m)
    (floodCut (faceAt m (0, 0))) L.failure (fun e he ↦ dual_mem_protectedFaces (v := 4*v) (e := e) he) ?_
    (outer_cross_box (by linarith [L.radius.2])) (L.failure_covers_answers hj hR)
  intro A hd
  have geom := squareFlood_geometry (v := 4*v) (R := R) (by linarith) (by linarith) hr A hd
  exact ⟨fun _ hx ↦ geom.1 (lt_of_lt_of_le hx (show v ≤ 4*v by linarith)), geom.2.1, geom.2.2.1, geom.2.2.2.1⟩

end StatMech.ThreeState.SquareBox.Increasing
