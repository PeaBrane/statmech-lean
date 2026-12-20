module

public import StatMech.CFT.Reflection.AutoGram
public import StatMech.CFT.Reflection.PairIsometry

/-! # Disk automorphisms as unitary substitutions on the centered pair sector -/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H}
  (I : SquareBox.ArmInput) (R : PairSpace I.F W K)
include R

private theorem automorphism (f g : ℂ → ℂ)
    (hf : ∀ {x y : ℂ}, Good x y → Good (f x) (f y))
    (hg : ∀ {x y : ℂ}, Good x y → Good (g x) (g y))
    (hi : ∀ z : ℂ, ‖z‖ < 1 → f (g z) = z)
    (he : ∀ x y u v : ℂ, Good x y → Good u v →
      ⟪unitPair W (f x) (f y), unitPair W (f u) (f v)⟫_ℂ =
        ⟪unitPair W x y, unitPair W u v⟫_ℂ) :
    ∃ T : H →L[ℂ] H, Acts W T f ∧ Acts W T.adjoint g := by
  obtain ⟨T, hb, hm, hu⟩ := unitPair_isometry R f he
  refine ⟨T, ⟨hb, hf, fun h ↦ hm _ _ h⟩, ⟨?_, hg, ?_⟩⟩
  · rwa [ContinuousLinearMap.adjoint.norm_map]
  intro x y h
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hh := hu z (unitPair W (g x) (g y))
  rwa [hm _ _ (hg h), hi _ h.1, hi _ h.2.1] at hh

theorem turn_operator {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ T : H →L[ℂ] H, Acts W T (turn a) ∧ Acts W T.adjoint (turn (-a)) := by
  have hn : ‖-a‖ < 1 := by simpa
  exact automorphism I R _ _ (fun h ↦ h.turn_pair ha) (fun h ↦ h.turn_pair hn)
    (fun _ hz ↦ by simpa using turn_neg_turn hn hz) (turn_inner I R ha)

theorem rot_operator {s : ℂ} (hs : ‖s‖ = 1) :
    ∃ T : H →L[ℂ] H, Acts W T (fun z ↦ s*z) ∧ Acts W T.adjoint (fun z ↦ conj s*z) := by
  have ht : ‖conj s‖ = 1 := (Complex.norm_conj _).trans hs
  exact automorphism I R _ _
    (fun h ↦ h.mul (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)) hs.le)
    (fun h ↦ h.mul (norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)) ht.le)
    (fun _ _ ↦ by simp [← mul_assoc, Complex.mul_conj', hs]) (rot_inner I R hs)

end StatMech.ThreeState.OS
