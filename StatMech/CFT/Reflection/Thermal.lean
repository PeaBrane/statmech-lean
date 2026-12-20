module

public import StatMech.CFT.Reflection
public import StatMech.CFT.RadialCalculus
public import StatMech.CFT.Reflection.ActionLaws
public import StatMech.CFT.Reflection.AffineOperators

/-!
# The thermal line on the reflected spin space

The point-spin hierarchy and finite FK estimates suffice. Spectral cutoffs,
the disk action, the circle representation and the two pair laws are constructed
on the actual centered pair sector.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState
open RadialGap ThermalPair

namespace OS

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}

omit [CompleteSpace H] in
/-- Recover the derivative factors of the two spins from the transformed distance. -/
theorem fix_law {S : Spectrum H} (A : S.DiskAction)
    (hg : ∀ b c : ℂ, b ≠ 0 → ‖c‖ + ‖b‖ < 1 →
      Acts W (A.G b c) (fun z ↦ b * z / (1 - c * z))) : A.FixPairLaw W := by
  intro b c hb hcb x y hx hy hxy
  have h := (hg b c hb hcb).map (show Good x y from ⟨hx, hy, hxy⟩)
  have hc : ‖c‖ < 1 := (le_add_of_nonneg_right (norm_nonneg b)).trans_lt hcb
  change A.G b c (unitPair W x y) =
    unitPair W (Spectrum.DiskAction.fixMap b c x) (Spectrum.DiskAction.fixMap b c y) at h
  rw [unitPair, map_smul, unitPair, Spectrum.DiskAction.fixMap_dist hc hx hy,
    Real.mul_rpow (by unfold Spectrum.DiskAction.pairScale; positivity) (norm_nonneg _),
    Complex.ofReal_mul, mul_comm, ← smul_smul] at h
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _).ne') h

/-- The adjoints are prescribed by the same affine operators chosen here. -/
theorem pair_action (I : SquareBox.ArmInput) (Q : PairSpace I.F W K)
    (hu : NeutralPairUpper I.F) (S : Spectrum H)
    (hd : ∀ r : ℝ, 0 < r → r < 1 → S.D r = Q.dilation I hu r) :
    ∃ A : S.DiskAction, A.Coherent ∧ A.Circle ∧ A.PairLaw W ∧ A.FixPairLaw W ∧
      ∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ‖A.T p b‖ ≤ 1 := by
  classical
  let T (p b : ℂ) : H →L[ℂ] H := if h : b ≠ 0 ∧ ‖p‖ + ‖b‖ < 1 then
    (affine_operator I Q hu p b h.1 h.2).choose else 0
  let G (b c : ℂ) := (T (conj c) (conj b)).adjoint
  have hrot (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by simp
  let R (t : ℝ) := (rot_operator I Q (hrot t)).choose
  have hr (t : ℝ) := (rot_operator I Q (hrot t)).choose_spec.1
  have ht (p b : ℂ) (hb : b ≠ 0) (hpb : ‖p‖ + ‖b‖ < 1) :
      Acts W (T p b) (fun z ↦ p + b*z) ∧
        Acts W (T p b).adjoint (fun z ↦ conj b * z / (1 - conj p*z)) := by
    rw [show T p b = _ from dite_eq_left (And.intro hb hpb)]
    exact (affine_operator I Q hu p b hb hpb).choose_spec
  have hg (b c : ℂ) (hb : b ≠ 0) (hcb : ‖c‖ + ‖b‖ < 1) :
      Acts W (G b c) (fun z ↦ b * z / (1 - c * z)) := by
    simpa only [starRingEnd_self_apply] using
      (ht (conj c) (conj b) (by simpa) (by simpa)).2
  obtain ⟨A, hA, hR, hW, hT, hG⟩ := disk_of_substitution Q S T G R
    (fun r h h' ↦ by rw [hd r h h']; exact acts_dilation I Q hu h h')
    (fun r h h' ↦ by rw [hd r h h']; exact Q.dilation_selfAdjoint I hu r h h')
    (fun p b hb hpb ↦ (ht p b hb hpb).1) hg hr (by intros; simp [G])
  exact ⟨A, hA, hR, hW, fix_law A hG, hT⟩

end OS

namespace SquareBox.ArmInput

variable (I : ArmInput) (hu : I.MixingData)

/-- Cutoffs for the radial semigroup acting on the reflected centered words. -/
def pairSpectrum : Spectrum I.PairHilbert :=
  Spectrum.ofSemigroup (I.pairDilation hu)
    (I.reflectedPairs.dilation_positive I (I.upper_of_mixing hu))
    (I.reflectedPairs.dilation_mul I (I.upper_of_mixing hu))
    (I.reflectedPairs.dilation_continuous I (I.upper_of_mixing hu))

/-- Section 3 on the square lattice. The two estimates give a simple thermal floor
and a unique positively oriented scalar with norm fusion at all disk centers. -/
theorem thermal_line (B : PairScale) (hl : I.SumData B) :
    (∀ v, (I.pairSpectrum hu).Above (4/5) v) ∧
    Module.finrank ℂ (LinearMap.range ((I.pairSpectrum hu).P (4/5)).toLinearMap) = 1 ∧
    ∃ A : (I.pairSpectrum hu).DiskAction, A.Coherent ∧ A.Circle ∧ A.PairLaw I.centeredPair ∧
      A.FixPairLaw I.centeredPair ∧
      (∀ p b : ℂ, b ≠ 0 → ‖p‖ + ‖b‖ < 1 → ‖A.T p b‖ ≤ 1) ∧
      ∃! c : ℝ, ∃! ε : I.PairHilbert, ThermalField A I.centeredPair c ε := by
  obtain ⟨A, hc, hr, hw, hg, ht⟩ := OS.pair_action I I.reflectedPairs
    (I.upper_of_mixing hu) (I.pairSpectrum hu) (fun _ _ _ ↦ rfl)
  obtain ⟨ha, hd, c, ε, he⟩ :=
    I.thermal_field hu (I.pairSpectrum hu) (fun _ _ _ ↦ rfl) B hl A hc hr hw
  exact ⟨ha, hd, A, hc, hr, hw, hg, ht, c, ⟨ε, he, fun _ h ↦ (h.unique he).2⟩,
    fun _ h ↦ (h.exists.choose_spec.unique he).1⟩

end SquareBox.ArmInput
end StatMech.ThreeState
