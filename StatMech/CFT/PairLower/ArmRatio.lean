module

public import StatMech.Potts.ArmNormalization
import Mathlib.Tactic.FinCases

/-! Fixed-ratio one-arm scaling at the integer radius seen by the mesh.
The same unscaled two-point probability is evaluated once at separation
r and once at unit separation on a coarser or finer mesh. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox

/-- The inner radius in lattice units is `innerIndex r k + 1`. -/
def innerIndex (r : ℝ) (k : ℕ) := ⌊(k + 1 : ℝ) * r⌋.toNat - 1

private theorem eventually_floor {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, (n : ℤ) + 1 ≤ ⌊(k + 1 : ℝ) * r⌋ := by
  have h : Tendsto (fun k : ℕ => (k + 1 : ℝ) * r) atTop atTop :=
    Tendsto.atTop_mul_const hr (tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (eventually_ge_atTop (((n : ℤ) + 1 : ℤ) : ℝ))] with k hk
  exact Int.le_floor.mpr hk

theorem innerIndex_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (innerIndex r) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_floor hr n] with k hk
  unfold innerIndex
  omega

private theorem bare_pair {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, (volumeLimit (unscaled k) 2 ![true,false] ![0,(r : ℂ)]).re =
      unitPair (innerIndex r k) := by
  filter_upwards [eventually_floor hr 0] with k hk
  have h : (innerIndex r k : ℤ) + 1 = ⌊(k + 1 : ℝ) * r⌋ := by
    unfold innerIndex
    omega
  have hc : cell k ∘ ![0,(r : ℂ)] = cell (innerIndex r k) ∘ ![0,1] := by
    funext i
    fin_cases i
    · simp [cell]
    · simpa [cell] using h.symm
  unfold unitPair
  apply congrArg Complex.re
  apply congrArg (limUnder atTop)
  funext R
  have hs : site k R ∘ ![0,(r : ℂ)] = site (innerIndex r k) R ∘ ![0,1] :=
    congrArg ((mark R) ∘ ·) hc
  simp only [SpinMesh.moment, unscaled, mesh, hs]
  rfl

namespace ArmInput

variable (A : ArmInput)

/-- Squared one-arm ratio, in precisely the normalization used by the pair. -/
theorem arm_ratio_sq {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => (A.π (innerIndex r k + 1 : ℝ) / A.π (k + 1 : ℝ)) ^ 2)
      atTop (𝓝 (r ^ ((-4 : ℝ) / 15))) := by
  have hj : Function.Injective ![0, (r : ℂ)] :=
    Matrix.injective_pair_iff_ne.mpr (Complex.ofReal_ne_zero.mpr hr.ne').symm
  have h := A.paper_limit.mesh ![true,false] ![0, (r : ℂ)] hj
  have hu := A.paper_limit.mesh ![true,false] ![0,1] (Matrix.injective_pair_iff_ne.mpr zero_ne_one)
  rw [A.base.two _ _ hj] at h
  rw [continuum_unit A.limit] at hu
  have ht := ((Complex.continuous_re.tendsto _).comp h).div
    (((Complex.continuous_re.tendsto _).comp hu).comp (innerIndex_tendsto hr)) (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.true_eq_false, ite_false,
    zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_re,
    Complex.one_re, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [bare_pair hr] with k hk
  simp only [Pi.div_apply, Function.comp_apply]
  rw [volume_unit_re, volume_scale, Complex.smul_re, smul_eq_mul, hk]
  change A.paperScale k ^ 2 * unitPair (innerIndex r k) /
    (A.paperScale (innerIndex r k) ^ 2 * unitPair (innerIndex r k)) = _
  have hp := unitPair_pos (innerIndex r k)
  have hs := A.π_pos (innerIndex r k + 1 : ℝ) (by positivity)
  have hl := A.π_pos (k + 1 : ℝ) (by positivity)
  have hc := Real.sqrt_pos.mpr A.C₂_pos
  unfold paperScale
  field_simp

/-- The one-arm exponent follows from the two-point scaling input. -/
theorem arm_ratio {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => A.π (innerIndex r k + 1 : ℝ) / A.π (k + 1 : ℝ))
      atTop (𝓝 (r ^ ((-2 : ℝ) / 15))) := by
  have h := (A.arm_ratio_sq hr).sqrt
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, show ((-4 : ℝ)/15) * (1/2) = -2/15 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact Real.sqrt_sq (div_nonneg (A.π_pos _ (by positivity)).le (A.π_pos _ (by positivity)).le)

end ArmInput
end StatMech.ThreeState.SquareBox
