module

public import StatMech.CFT.Reflection.ChargedGap
public import StatMech.CFT.Reflection.Origin
public import StatMech.CFT.Reflection.Restriction
public import StatMech.CFT.Reflection.ShiftMesh
public import StatMech.CFT.Reflection.SpinOverlap
public import StatMech.CFT.Reflection.UpperIsometry
public import StatMech.CFT.Reflection.WordDilation
public import StatMech.CFT.Reflection.WordFactor
public import StatMech.CFT.Reflection.WordSymmetry

/-!
# The radial spectrum of the spin-generated Hilbert space

In §3 the uniform bound on a single word can be obtained before the mesh limit.
Translate by whole rows in the half-plane and use the midpoint inequality from
reflection positivity. Inversion and scaling transport this bound to the disk.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.SquareBox.ArmInput
open OS RadialGap ThermalPair

variable (I : ArmInput)

/-- The operators and cutoffs on the full reflected space, with the action on
every disk word and the strong boundary value at radius one. -/
structure Radial where
  S : Spectrum I.reflectedSpace.H
  words : OnWords I I.reflectedSpace S
  positive : ∀ r, 0 < r → r < 1 → (S.D r).IsPositive
  bound : ∀ r, ‖S.D r‖ ≤ 1
  mul : ∀ r t, 0 < r → r < 1 → 0 < t → t < 1 → S.D (r * t) = (S.D r).comp (S.D t)
  strong : ∀ w, ContinuousOn (fun r ↦ S.D r w) (Set.Ioo (0 : ℝ) 1)
  boundary : ∀ w, Tendsto (fun r ↦ S.D r w) (𝓝[<] 1) (𝓝 w)

/-- The construction needs only the point input, even on words of arbitrary length. -/
def radial : I.Radial := by
  let G := I.reflectedSpace
  have h := word_spectrum I G
    (word_factor I G (liftUp_bound I G) (flipUp_bound I G) (realScale_bound I G))
    (radVec_symmetric I G)
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2.1, h.choose_spec.2.2.2.2.2⟩

/-- The two spin states have dimension 2/15 and the unit-pair normalization. -/
theorem origin (a : Bool) :
    ‖originSpin I I.reflectedSpace a‖ = 1 ∧ ∀ r : ℝ, 0 < r → r < 1 →
      I.radial.S.D r (originSpin I I.reflectedSpace a) =
        (↑(r ^ (2 / 15 : ℝ) : ℝ) : ℂ) • originSpin I I.reflectedSpace a :=
  ⟨originSpin_norm I _ a, originSpin_energy I _ _ I.radial.words a⟩

/-- Quantitative suppression of all states orthogonal to the origin spin in its sector.
The power comes from the reflected diagonal instance of the charged cross estimate. -/
theorem charged_estimate (a : Bool) {η : ℝ} (hc : ChargedCross I I.reflectedSpace a η)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) (v : I.reflectedSpace.H)
    (hv : v ∈ sector I I.reflectedSpace (clock a)) :
    ‖I.radial.S.scaled (2/15) r v -
      ⟪originSpin I I.reflectedSpace a, v⟫_ℂ • originSpin I I.reflectedSpace a‖ ≤ r ^ η * ‖v‖ :=
  charged_gap I _ _ I.radial.words I.radial.positive a (I.origin a).1 (I.origin a).2 hc r hr hr' v hv

/-- Equal charges fuse to the opposite spin with the prescribed three-point coefficient. -/
theorem charged_fusion (a : Bool) (p : domain) {η : ℝ} (hη : 0 < η)
    (hc : ChargedCross I I.reflectedSpace (!a) η) :
    Tendsto (fun r ↦ I.radial.S.scaled (2/15) r
      (diskVec I I.reflectedSpace (fun _ ↦ a) (sites p))) (𝓝[>] 0)
      (𝓝 ((↑(I.K * ‖p.val.1 - p.val.2‖ ^ ((-2 : ℝ) / 15)) : ℂ) •
        originSpin I I.reflectedSpace (!a))) := by
  let v := diskVec I I.reflectedSpace (fun _ ↦ a) (sites p)
  have hv : v ∈ sector I I.reflectedSpace (clock (!a)) := by
    have he : (∑ _ : Fin 2, clock a) = clock (!a) := by cases a <;> decide
    exact he ▸ diskVec_mem_sector I I.reflectedSpace (fun _ ↦ a) (sites p)
  rw [← spin_overlap I I.reflectedSpace a p]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ℝ ↦ r ^ η * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.rpow_const_nhds_zero hη)).mul_const ‖v‖
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hr'
  rw [dist_eq_norm]
  exact I.charged_estimate (!a) hc r hr hr' v hv

/-- The thermal scalar has dimension 4/5 also for the full geometric action. -/
theorem thermal_energy {hu : I.MixingData} {A : (I.pairSpectrum hu).DiskAction}
    {c : ℝ} {ε : I.PairHilbert} (h : ThermalField A I.centeredPair c ε)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    I.radial.S.D r (I.reflectedPairs.ι ε) =
      (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • I.reflectedPairs.ι ε := by
  rw [word_restrict I _ I.radial.words hu r hr hr', h.energy r hr hr', map_smul]

end StatMech.ThreeState.SquareBox.ArmInput
