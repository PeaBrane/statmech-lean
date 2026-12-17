module

public import StatMech.Probability.Fourier
public import StatMech.Riesz.Main

/-! First harmonic of the periodic Palm gas at finite N. -/
@[expose] public section
open MeasureTheory StatMech.Fourier
namespace Peapods.NegativeRiesz

/-- Expected squared modulus of the normalized Fourier amplitude at frequency one.
The lower bound is strictly positive for β > 192π² / (a²(1-a)), uniformly in N. -/
theorem fourier_intensity_lower {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N : ℕ} (hN : 2 ≤ N) :
    max (1 - 2 * Real.pi ^ 2 * (96 / (a ^ 2 * (1 - a)) / β)) 0 ^ 2 ≤
      ∫ y, ‖amplitude N (pos N y)‖ ^ 2 ∂palmLaw a β N := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_palmLaw ha0.le ha1.le hβ.le hN1
  exact intensity_lower hN1 (pos N) (fun i ↦ (continuous_pos i).measurable)
    (fun _ hi ↦ integrable_sq_sub_palm ha0 ha1 hβ hN hi)
    (fun _ hi ↦ integral_sq_sub_le_palm ha0 ha1 hβ hN hi)

end Peapods.NegativeRiesz
