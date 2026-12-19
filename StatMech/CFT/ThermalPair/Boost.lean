module

public import StatMech.CFT.PairLower
public import StatMech.CFT.ThermalPair

/-! Finite FK inputs for the thermal projection. The sum over the two charge
orientations needs no bound on the extra joined-wiring event in the lower estimate. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open RadialGap SquareBox

/-- The separated- and overlapping-scale bounds on finite increments along
all sufficiently large free boxes, with a threshold for each mesh. -/
def SquareBox.ArmInput.MixingData (A : ArmInput) : Prop :=
  ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ᶠ k in atTop, R k ≤ r k) →
    NeutralPair.Mixing (fun k ↦ mesh A.paperScale A.paperScale_pos k (r k))

namespace ThermalPair.Model
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Spectrum H}
  {W : ℂ → ℂ → H} (A : ArmInput) (h : ThermalPair.Model S A.F W) (B : PairScale)
  (hu : A.MixingData) (hl : A.SumData B)
include h hu hl

theorem thermal_of_boost :
    (∀ v, S.Above (4 / 5) v) ∧ S.P (4 / 5) (W (1/2) (-(1/2))) ≠ 0 := by
  have ht := A.upper_of_mixing hu
  exact ⟨h.above ht, h.nonzero ht (h.lower_of_sum A.laws (A.sum_lower_of_boost B hl))⟩

theorem fusion_of_boost :
    ∃ (C : ℝ) (ε : H), 0 < C ∧ ‖ε‖ = 1 ∧
      (∀ r : ℝ, 0 < r → r < 1 → S.D r ε = (↑(r ^ (4 / 5 : ℝ) : ℝ) : ℂ) • ε) ∧
      Tendsto (fun r : ℝ ↦ (↑(r ^ (-8 / 15 : ℝ) : ℝ) : ℂ) • W (↑(r/2)) (-↑(r/2)))
        (𝓝[>] 0) (𝓝 ((C : ℂ) • ε)) :=
  h.fusion (A.upper_of_mixing hu) (h.lower_of_sum A.laws (A.sum_lower_of_boost B hl))

end ThermalPair.Model
end StatMech.ThreeState
