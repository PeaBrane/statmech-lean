module

public import StatMech.CFT.PlaneLimit
public import StatMech.CFT.ReferenceGauge
public import StatMech.CFT.SpinRay
public import StatMech.CFT.VacuumRings
public import StatMech.Potts.ArmNormalization
public import StatMech.Potts.RingsOfCrossings

/-!
# The four-spin functions of the three-state Potts point-spin limits

The reconstruction of the four-point problem, applied to the point-spin limits of the
critical square lattice. The limits and the analytic properties of the limiting four-spin
function are assumptions.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open FourSpin

namespace FourSpinPotts

private theorem threeForm_unique {F : Correlations} {g g' : ℝ} (h : ThreeForm F g)
    (h' : ThreeForm F g') : g = g' := by
  let x := fun i : Fin 3 ↦ (i.val : ℂ)
  have hx : Function.Injective x := fun _ _ he ↦ Fin.ext (Nat.cast_injective (R := ℂ) he)
  exact mul_right_cancel₀ (threeFactor_pos hx).ne'
    (Complex.ofReal_injective ((h x hx).symm.trans (h' x hx)))

end FourSpinPotts

namespace SquareBox
open FourSpinPotts

/-- **The four-spin functions are those of central charge 4/5.** Assume the point-spin limits of
the critical square lattice (`A`), vacuum coefficient one (`hv`), real analyticity of the ++−−
four-spin function at separated points (`charged`), a local kernel which agrees with that function
on the diagonal and solves the second-order equation in each variable (`kernel`), and that the
equal-charge collision has coefficient `K²` (`spin`), where `K` is the three-spin constant. Then
`K` is the explicit amplitude, and on the lens the three four-spin functions are the explicit ones.
Nothing is claimed about five or more spins. -/
theorem ArmInput.four_spin_of_vacuum (A : ArmInput) (hv : ReferenceGauge.UnitVacuum A.F)
    (charged : AnalyticOnNhd ℝ (A.F 4 (fourWord 0)) {x | Function.Injective x})
    (kernel : Nonempty (FourKernel A.F))
    (spin : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * fourReduced A.F 0 ((t : ℂ) ^ 15))
      (𝓝[>] 0) (𝓝 ((A.K : ℂ) ^ 2)))
    (N : FourSpin.Normalization) :
    A.K = N.amplitude ∧ ∃ f : SpinForms A.F A.K, ∀ i z, z ∈ lens → f.u i z = N.solution i z := by
  obtain ⟨_, hs⟩ := A.finite
  have low : LowPointInput A.F :=
    ⟨charged, kernel, hv, fun _ hg ↦ threeForm_unique hg A.triple ▸ spin⟩
  obtain ⟨f⟩ := hs.forms_of_kernel A.covariant A.continuous low N
  rw [threeForm_unique A.triple f.three]
  exact ⟨rfl, f, (hs.reconstruct_low f N).2.2⟩

/-- The same conclusion with the vacuum coefficient derived from the published box-crossing
theorem `FreeCrossings`. Analyticity, the second-order equation and the equal-charge collision
remain assumptions. -/
theorem ArmInput.four_spin_of_crossings (A : ArmInput) (h : FreeCrossings)
    (charged : AnalyticOnNhd ℝ (A.F 4 (fourWord 0)) {x | Function.Injective x})
    (kernel : Nonempty (FourKernel A.F))
    (spin : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * fourReduced A.F 0 ((t : ℂ) ^ 15))
      (𝓝[>] 0) (𝓝 ((A.K : ℂ) ^ 2)))
    (N : FourSpin.Normalization) :
    A.K = N.amplitude ∧ ∃ f : SpinForms A.F A.K, ∀ i z, z ∈ lens → f.u i z = N.solution i z :=
  A.four_spin_of_vacuum (A.unitVacuum_of_rings (uniformRings_of_crossings h)) charged kernel spin N

/-- **The four-spin functions from crossings, analyticity and the second-order equation.** The
published box-crossing theorem `FreeCrossings` gives both the vacuum coefficient and the
equal-charge collision. The point-spin limits (`A`), real analyticity (`charged`) and the
second-order equation (`kernel`) remain assumptions. Nothing is claimed about five or more
spins. -/
theorem ArmInput.four_spin (A : ArmInput) (h : FreeCrossings)
    (charged : AnalyticOnNhd ℝ (A.F 4 (fourWord 0)) {x | Function.Injective x})
    (kernel : Nonempty (FourKernel A.F)) (N : FourSpin.Normalization) :
    A.K = N.amplitude ∧ ∃ f : SpinForms A.F A.K, ∀ i z, z ∈ lens → f.u i z = N.solution i z :=
  A.four_spin_of_crossings h charged kernel (A.spinRay_of_rings (uniformRings_of_crossings h)) N

end SquareBox
end StatMech.ThreeState
