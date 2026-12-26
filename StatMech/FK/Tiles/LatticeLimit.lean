module

public import StatMech.FK.Tiles.ArrowLimit
public import StatMech.FK.Tiles.LatticeRoot

/-!
# Joint lattice reduction at a fixed mesh

All nodes use the same empty unprojected arrow law. The fixed-support hypotheses
are geometric data on finitely many ports, including the diagrams used for the
two norm children of each active insertion. The plane angular estimate refers to
the integrals of those same local readings.

The thresholds on the torus may depend on the mesh and probes. The bound on runs
and the tolerance determining the mesh threshold are fixed for the finite atlas.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram PlaneTrace LocalLaw

variable {lam c₀ A δ K b C ε : ℝ} {n k : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {ι ν : Type*} {p : ι → Pattern lam c₀} {i : ι}
  {seq : ℕ → TorusStencil} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {tips fragments : ∀ j, Flag (seq j).M → ℝ}

/-- The drawing and all active angular inequalities hold on a common torus tail.
The root identity determines the limiting norm of the first graph node. -/
theorem Direct.of_lattice [Finite ν] (F : AngularFamily ν)
    (H : ReferenceLaw lam (fun j ↦ ((seq j).M : ℕ)) μ)
    (D : ∀ j, ν → Comb (seq j).M) (s : ∀ a, FixedSum (fun j ↦ D j a))
    (hn : 0 < n) (mesh : ((p i).lines u v k : ℝ) + 1 ≤ ε * n)
    (hb : 0 < b) (hC : 0 ≤ C) (hK : (p i).plan.inventoryBound * (C + log 2) ≤ K)
    (cuts : F.Cuts D atTop)
    (angles : ∀ a c, F.Active a c →
      ‖H.total (s a)‖ ≤ exp C * (n : ℝ) ^ (-insertion (lam / π) c) *
        (√‖H.total (s (F.child a true))‖ * √‖H.total (s (F.child a false))‖))
    (hz : ∀ᶠ j in atTop, Nonempty
      (LatticeData (p i) (seq j) (tips j) (fragments j) A δ K b ε n k B u v F (D j))) :
    Direct p A δ K n B u v (H.total (s F.root) / (b : ℂ)) := by
  have conv (a : ν) : Tendsto
      (fun j ↦ ‖Comb.value lam (D j a)‖ / ‖(empty (seq j).M).value lam‖)
      atTop (𝓝 ‖H.total (s a)‖) := by
    simpa only [norm_div] using (H.tendsto_total (s a)).norm
  refine ⟨i, b, H.total (s F.root), seq, tips, fragments, hb, rfl, H.grows, ?_, fun hw ↦ ?_⟩
  · refine (H.tendsto_total (s F.root)).norm.congr' ?_
    filter_upwards [hz] with j hj
    obtain ⟨z⟩ := hj
    rw [z.root, ← root_labeled (seq j) (B.G lam n) (tips j) (fragments j), root, stencil_eq]
    rfl
  have hp := F.plane_of_norms (W := fun a ↦ H.total (s a)) hn angles
  have hne : ‖H.total (s F.root)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hw (by simp [h])
  have ha := F.eventually_angular H.pos (by linarith [H.upper, pi_pos]) conv hne cuts hp
  have room := H.grows.eventually (eventually_ge_atTop (2 * ((p i).lines u v k + 1)))
  filter_upwards [hz, ha, room] with j hj hj' hM _
  obtain ⟨z⟩ := hj
  exact z.drawing hn mesh (by omega) hC hK hj'

/-- If the background data and paths are projected from the plane, this graph
root is exactly the eight-term mixed limit read from the original ports. -/
theorem lattice_root_eq_eight (F : AngularFamily ν)
    (H : ReferenceLaw lam (fun j ↦ ((seq j).M : ℕ)) μ)
    (D : ∀ j, ν → Comb (seq j).M) (s : ∀ a, FixedSum (fun j ↦ D j a))
    (hz : ∀ᶠ j in atTop, Nonempty
      (LatticeData (p i) (seq j) (tips j) (fragments j) A δ K b ε n k B u v F (D j)))
    {R : Routes} {U : Finset Port} (hr : R.Projects seq)
    (hd : FixedData (fun j ↦ (seq j).D) U) :
    H.total (s F.root) =
      eight (fun e x y ↦ ∫ ω, H.read (hr.inserted H.grows hd lam e x y) ω ∂μ) := by
  refine tendsto_nhds_unique ((H.tendsto_total (s F.root)).congr' ?_) (hr.root_limit H hd)
  filter_upwards [hz] with j hj
  obtain ⟨z⟩ := hj
  rw [z.root, ← root_labeled (seq j) (B.G lam n) (tips j) (fragments j), root, stencil_eq]
  rfl

end StatMech.Tiles.TorusStencil
