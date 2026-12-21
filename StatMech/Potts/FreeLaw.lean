module

public import StatMech.Analysis.IncreasingLaw
public import StatMech.Analysis.UpperEvents
public import StatMech.Gibbs.Existence
public import StatMech.Potts.AmbientBonds
public import StatMech.Potts.ConnectionSpin
public import StatMech.Potts.OpenReach

/-!
# The infinite-volume free FK measure at the square self-dual parameter

All meshes read the same law on the integer lattice. The convergence proof
uses stochastic comparison with the old box padded by closed bonds.
It makes no assertion about a wired limit, percolation or criticality.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory

namespace StatMech.ThreeState.SquareBox
open Network SpinExhaustion

abbrev BondSpace := squareLattice.edgeSet → Bool

/-- The observed finite-volume FK configuration, with every exterior bond closed. -/
def boxLaw (r : ℕ) : ProbabilityMeasure BondSpace :=
  ((net r).fk (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt_nonneg _) 3 (by norm_num)).law
    (globalBonds r)

theorem boxLaw_event (r : ℕ) (U : Set BondSpace) (hU : MeasurableSet U) :
    (boxLaw r : Measure BondSpace).real U =
      (unscaled 0 r).event 0 (fun A ↦ globalBonds r A ∈ U) := by
  rw [← integral_indicator_one hU, boxLaw, Weight.integral_law, SpinMesh.event, pow_zero, one_mul]
  congr 1

theorem boxLaw_mono (U : Set BondSpace) (hc : IsClopen U) (hu : IsUpperSet U) :
    Monotone (fun r ↦ (boxLaw r : Measure BondSpace).real U) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [boxLaw_event _ _ hc.1.measurableSet, boxLaw_event _ _ hc.1.measurableSet]
  let i := (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0).step r
  refine i.event_mono (fun A ↦ globalBonds r A ∈ U) (fun A ↦ globalBonds (r+1) A ∈ U)
    (fun _ _ h ↦ hu (globalBonds_mono _ h)) ?_ 0
  intro A hA
  change globalBonds (r+1) (A.map (edge r)) ∈ U
  exact (globalBonds_step r A).symm ▸ (show globalBonds r A ∈ U from hA)

def freeLaw : ProbabilityMeasure BondSpace :=
  (exists_tendsto_increasing_law boxLaw boxLaw_mono).choose

theorem freeLaw_tendsto : Tendsto boxLaw atTop (𝓝 freeLaw) :=
  (exists_tendsto_increasing_law boxLaw boxLaw_mono).choose_spec

theorem freeLaw_event (U : Set BondSpace) (ho : IsOpen U) (hu : IsUpperSet U) :
    Tendsto (fun r ↦ (boxLaw r : Measure BondSpace).real U) atTop
      (𝓝 ((freeLaw : Measure BondSpace).real U)) :=
  tendsto_upper_event boxLaw_mono freeLaw_tendsto U ho hu

variable {n : ℕ}

def planeConnects (B : Setoid (Fin n)) (p : Fin n → ℤ × ℤ) : Set BondSpace :=
  {ω | ∀ i j, B i j → (openGraph squareLattice ω).Reachable (p i) (p j)}

theorem freeConn_eq (k : ℕ) (B : Setoid (Fin n)) (x : Fin n → ℂ) :
    freeConn k n B x = (freeLaw : Measure BondSpace).real (planeConnects B (cell k ∘ x)) := by
  apply tendsto_nhds_unique (freeConn_tendsto k B x)
  have ho := isOpen_connections squareLattice B (cell k ∘ x)
  refine (freeLaw_event _ ho (isUpperSet_connections _ _ _)).congr' ?_
  filter_upwards [eventually_all.mpr fun i ↦ eventually_mem (cell k (x i))] with r hr
  rw [boxLaw_event _ _ ho.measurableSet]
  have he : (fun A : Finset (Edge r) ↦ globalBonds r A ∈ planeConnects B (cell k ∘ x)) =
      (unscaled k r).connects B x := by
    funext A
    apply propext
    have h (i j : Fin n) :
        (openGraph squareLattice (globalBonds r A)).Reachable (cell k (x i)) (cell k (x j)) ↔
          (net r).Linked A (site k r (x i)) (site k r (x j)) := by
      rw [← global_reachable, site_val (hr i), site_val (hr j)]
    exact ⟨fun H _ _ hij ↦ (h _ _).mp (H _ _ hij), fun H _ _ hij ↦ (h _ _).mpr (H hij)⟩
  change (unscaled 0 r).event 0 (fun A ↦ globalBonds r A ∈ planeConnects B (cell k ∘ x)) = _
  refine (congrArg (fun P : Finset (Edge r) → Prop ↦ (unscaled 0 r).event 0 P) he).trans ?_
  simp only [SpinMesh.connectionMass, SpinMesh.event, unscaled, mesh, one_pow]
  rfl

def lawConnections (k : ℕ) : PartitionDensities := fun _ B x ↦
  (freeLaw : Measure BondSpace).real (planeConnects B (cell k ∘ x))

/-- A single global bond law determines every free-volume mixed spin moment. -/
theorem volumeLimit_freeLaw (k : ℕ) (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (unscaled k) n s x = partitionSpin (exactDensities (lawConnections k)) n s x := by
  refine FreeConnections.spin (Q := lawConnections) ?_ k s x
  intro j m C y
  unfold lawConnections
  rw [← freeConn_eq]
  exact freeConn_tendsto j C y

end StatMech.ThreeState.SquareBox
