module

public import StatMech.CFT.Reflection.Automorphisms
public import StatMech.CFT.Reflection.Factor
public import StatMech.CFT.Reflection.Substitution

/-!
# Affine contractions and their adjoints on centered pairs

The polar decomposition of a complex dilation uses a rotation and a positive
radial contraction. In the centered chart of §3, the reverse composition
of the adjoints realizes the reflected disk map on the same pair space.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS
open ThermalPair

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}
  (I : SquareBox.ArmInput) (R : PairSpace I.F W K) (hu : NeutralPairUpper I.F)

include I R hu

/-- A complex dilation acts by substitution. Its adjoint conjugates the scale. -/
theorem scale_operator {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    ∃ T : H →L[ℂ] H, Acts W T (fun z ↦ s * z) ∧ Acts W T.adjoint (fun z ↦ conj s * z) := by
  have hn := norm_pos_iff.mpr hs
  let u := s / (‖s‖ : ℂ)
  have hunit : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_of_nonneg hn.le, div_self hn.ne']
  have hmul : u * (‖s‖ : ℂ) = s := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')
  have hconj := congrArg (starRingEnd ℂ) hmul
  rw [map_mul, Complex.conj_ofReal] at hconj
  obtain ⟨U, hU, hU'⟩ := rot_operator I R hunit
  have hD := acts_dilation I R hu hn hs'
  refine ⟨U.comp (R.dilation I hu ‖s‖), (hU.comp hD).congr ?_, ?_⟩
  · intro z _
    rw [← mul_assoc, hmul]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (R.dilation_selfAdjoint I hu _ hn hs')]
  refine (hD.comp hU').congr ?_
  intro z _
  rw [mul_left_comm, ← mul_assoc, hconj]

/-- A strict affine embedding and its circle reflection act by adjoint contractions. -/
theorem affine_operator (p b : ℂ) (hb : b ≠ 0) (hpb : ‖p‖ + ‖b‖ < 1) :
    ∃ T : H →L[ℂ] H, Acts W T (fun z ↦ p + b * z) ∧
      Acts W T.adjoint (fun z ↦ conj b * z / (1 - conj p * z)) := by
  obtain ⟨a, s, c, ha, hs, hs', hc, hf, hg⟩ := affine_factor p b hb hpb
  obtain ⟨A, hA, hA'⟩ := turn_operator I R ha
  obtain ⟨B, hB, hB'⟩ := scale_operator I R hu hs hs'
  obtain ⟨C, hC, hC'⟩ := turn_operator I R hc
  refine ⟨A.comp (B.comp C), (hA.comp (hB.comp hC)).congr fun z hz ↦ (hf z hz).symm, ?_⟩
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
  exact ((hC'.comp hB').comp hA').congr fun z hz ↦ (hg z hz).symm

end StatMech.ThreeState.OS
