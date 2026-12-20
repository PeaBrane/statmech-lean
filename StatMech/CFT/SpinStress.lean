module

public import StatMech.CFT.ContourDilation
public import StatMech.CFT.SpinRadial
import Mathlib.Tactic.NormNum

/-!
# Charge from the reflected thermal state

Apply the scalar dilation test to the vacuum and the thermal field produced by
the two lattice bounds. The contour comparison needs only their preimages,
the scalar zero-mode identities and the vacuum Ward test on detector words.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.SquareBox.ArmInput
open RadialGap ThermalPair Virasoro

variable (I : ArmInput) (hu : I.MixingData) (B : PairScale) (hl : I.SumData B)

include hl in
theorem exists_thermal_scalar :
    ∃ e : I.PairHilbert, ‖e‖ = 1 ∧
      (∀ r : ℝ, 0 < r → r < 1 → I.radial.S.D r (I.reflectedPairs.ι e) =
        (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • I.reflectedPairs.ι e) ∧
      ∃ (A : (I.pairSpectrum hu).DiskAction) (c : ℝ), ThermalField A I.centeredPair c e := by
  obtain ⟨_, _, A, _, _, _, _, _, c, ⟨e, h, _⟩, _⟩ := I.thermal_line hu B hl
  exact ⟨e, h.unit, I.thermal_energy h, A, c, h⟩

/-- The positively oriented field selected by neutral pair fusion. -/
def thermalState : I.PairHilbert := (I.exists_thermal_scalar hu B hl).choose

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {C : ℂ}
  (D : ContourCore K I.reflectedSpace.H C)

/-- The scalar part of the dilation Ward identity on one domain vector. -/
def ScalarDerivative (v : K) : Prop :=
  Tendsto (fun r : ℝ ↦ (r - 1)⁻¹ • (I.radial.S.D r (D.embed v) - D.embed v))
    (𝓝[<] 1) (𝓝 ((2 : ℝ) • D.embed (D.mode 0 v)))

/-- The charge, stress norm and level-two null relation on a compatible contour core.
The weights and positive-mode annihilation are consequences of radial scaling. -/
theorem stress_charge (A : WardDetector I.reflectedSpace.H) {Ω ε : K}
    (hΩ : D.embed Ω = OS.Ω I I.reflectedSpace)
    (hε : D.embed ε = I.reflectedPairs.ι (I.thermalState hu B hl))
    (cov : ∀ (n : ℤ), 0 < n → ∀ v w : K, I.radial.S.D (1/2) (D.embed v) = D.embed w →
      D.embed (D.mode n w) =
        (↑((1/2 : ℝ) ^ n) : ℂ) • I.radial.S.D (1/2) (D.embed (D.mode n v)))
    (h0 : I.ScalarDerivative D Ω) (h1 : I.ScalarDerivative D ε)
    (i : A.words → D.words) (hi : ∀ x, (i x : I.reflectedSpace.H) = (x : I.reflectedSpace.H))
    (h : ∀ x, ⟪D.embed Ω, D.contour 2 (i x)⟫_ℂ = A.ward x) :
    2 * C = 4 / 5 ∧ ‖D.mode (-2) Ω‖ ^ 2 = 2 / 5 ∧ D.toVirasoro.thermalVector ε = 0 := by
  have hs := (I.exists_thermal_scalar hu B hl).choose_spec
  refine D.detector_saturation A ?_ ?_ ?_ ?_ (D.represents A Ω i hi h)
  · have hw := D.scalar_primary I.radial.S I.radial.bound cov (v := Ω) (a := 0)
      zero_lt_one (fun r hr hr' ↦ by
        rw [hΩ, OS.word_vacuum I _ _ I.radial.words r hr hr']
        simp) h0
    simpa using hw
  · rw [← D.embed.inner_map_map, hΩ]
    exact I.reflectedPairs.unit
  · have hw := D.scalar_primary I.radial.S I.radial.bound cov (v := ε) (a := 4/5)
      (by norm_num) (fun r hr hr' ↦ by rw [hε]; exact hs.2.1 r hr hr') h1
    norm_num at hw
    exact hw
  · have he : ‖D.embed ε‖ = 1 := by rw [hε, I.reflectedPairs.ι.norm_map]; exact hs.1
    intro hh
    simp [hh] at he

end StatMech.ThreeState.SquareBox.ArmInput
