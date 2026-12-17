module

public import StatMech.Analysis.SlitGauss
public import StatMech.CFT.Doublets
import Mathlib.Tactic.Linarith

/-! The two charged four-spin blocks continued to the upper and lower half-planes. -/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.FourSpin
open Channel

/-- The charged blocks in parafermion, spin order. In the spin factor the two
upper parameters are swapped so the lower one is twice the second. -/
def slitPair (z : ℂ) : Concrete.Doublet :=
  (z ^ ((order parafermion : ℂ) / 15) *
    ((1 - z) ^ exponent parafermion * slitGauss (a parafermion) (b parafermion) z),
   z ^ ((order spin : ℂ) / 15) * ((1 - z) ^ exponent spin * slitGauss (b spin) (a spin) z))

/-- At every nonreal cross ratio both principal powers avoid their cuts. -/
theorem slitPair_analytic (z : ℂ) (hi : z.im ≠ 0) : AnalyticAt ℂ slitPair z := by
  have hz := Complex.mem_slitPlane_iff.mpr (Or.inr hi)
  have hw : 1 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr (by simpa))
  have h : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x) z := by fun_prop
  unfold slitPair
  apply AnalyticAt.prod <;>
    exact (analyticAt_id.cpow analyticAt_const hz).mul
      ((h.cpow analyticAt_const hw).mul (slitGauss_analyticAt hw))

private theorem slit_eq_of_pos {α β z : ℂ} (hb : 0 < β.re) (hz : ‖z‖ < 1) :
    slitGauss α β z = ordinaryHypergeometric α β (2 * β) z := by
  refine slitGauss_eq ?_ ?_ hz <;> intro n he <;> apply_fun Complex.re at he <;>
    norm_num at he <;> linarith [Nat.cast_nonneg (α := ℝ) n]

/-- On the nonreal part of the original series disk this is exactly the charged pair. -/
theorem slitPair_eq (z : ℂ) (_hi : z.im ≠ 0) (hz : ‖z‖ < 1) : slitPair z = chargedPair z := by
  have hp : 2 * b parafermion = c parafermion := by norm_num [b, c]
  have hs : 2 * a spin = c spin := by norm_num [a, c]
  have he : ordinaryHypergeometric (b spin) (a spin) (c spin) z = gauss spin z := by
    rw [gauss, ordinaryHypergeometric, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
  rw [slitPair, slit_eq_of_pos (β := b parafermion) (by norm_num [b]) hz,
    slit_eq_of_pos (β := a spin) (by norm_num [a]) hz, hp, hs, he]
  rfl

end StatMech.ThreeState.FourSpin
