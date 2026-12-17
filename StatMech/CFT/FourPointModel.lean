module

public import StatMech.CFT.FourPointUnique
import Mathlib.Tactic.FinCases

/-!
# A normalized solution of the four-point problem

The three charge projections produce scalar functions with prescribed
vacuum coefficients. The equal-charge spin coefficient is strictly
positive and fixes a positive three-point amplitude.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix
namespace StatMech.ThreeState.FourSpin.Normalization
open Concrete

variable (N : Normalization)

def amplitude : ℝ := Real.sqrt 2 * ‖N.d 4‖ / ‖N.d 0‖
def density : ℂ := 2 / (star (N.d 0) * N.d 0)
def matrices (i : Fin 3) : Pairing := N.density • ![S,U,V] i
def solution (i : Fin 3) (z : ℂ) := evaluate (N.matrices i) (N.column z)

theorem amplitude_pos : 0 < N.amplitude := by
  have h0 := norm_pos_iff.mpr (N.nz 0)
  have h4 := norm_pos_iff.mpr (N.nz 4)
  unfold amplitude
  positivity

theorem amplitude_sq : (N.amplitude : ℂ)^2 = N.density * (star (N.d 4) * N.d 4) := by
  unfold amplitude density
  rw [← Complex.ofReal_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_pow]
  ring

theorem matrices_covariant : Covariant (N.matrices 0) (N.matrices 1) (N.matrices 2) :=
  standard.smul N.density

private theorem matrices_fixed (i : Fin 3) :
    star exchange * N.matrices i * exchange = N.matrices (![0,2,1] i) := by
  fin_cases i
  · exact N.matrices_covariant.fixed
  · exact N.matrices_covariant.swap
  · exact N.matrices_covariant.back

private theorem matrices_flip (i : Fin 3) :
    star Concrete.crossing * N.matrices i * Concrete.crossing = N.matrices (![2,1,0] i) := by
  fin_cases i
  · exact N.matrices_covariant.flip
  · exact N.matrices_covariant.keep
  · apply crossing_iff.mpr
    intro x
    have he := crossing_iff.mp N.matrices_covariant.flip (H x)
    rw [H_involutive] at he
    change N.matrices 2 *ᵥ H x = H (N.matrices 0 *ᵥ x)
    rw [he, H_involutive]

private theorem vacuum_coeff (i : Fin 3) :
    star (N.d 0) * (N.matrices i 0 0 * N.d 0) = if i = 0 then 0 else 1 := by
  have hs : S 0 0 = 0 := (orbit.on_neutral 0 (by decide)).1
  have hu : U 0 0 = 1 / 2 := (orbit.doublet 0 (by decide)).1
  have hv : V 0 0 = 1 / 2 := (orbit.doublet 0 (by decide)).2.1
  have hz : star (N.d 0) * (N.density * (1/2) * N.d 0) = 1 := by
    have hn := N.nz 0
    have hn' := star_ne_zero.mpr hn
    unfold density
    field_simp
  fin_cases i <;> simp [matrices, hs, hu, hv] <;> simpa using hz

private theorem charged_form (x : Paths) :
    evaluate (N.matrices 0) x =
      N.density * (star (x 4) * x 4 + star (x 5) * x 5) := by
  have he : S = Orbit.chargedProjector := orbit.projectors.1
  change evaluate (N.density • S) x = _
  rw [he, evaluate, Matrix.smul_mulVec, dotProduct_smul, Orbit.chargedProjector]
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]

private theorem leading_spin :
    Tendsto (fun ξ : ℂ ↦ ξ * N.lifted ξ 4) (𝓝[≠] 0) (𝓝 (N.d 4)) := by
  have ht := (six_leading 4).const_mul (N.d 4)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards with ξ
  rw [show power 4 = -1 by decide, zpow_neg_one, div_inv_eq_mul, lifted]
  ring

private theorem leading_para :
    Tendsto (fun ξ : ℂ ↦ ξ * N.lifted ξ 5) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := ((six_leading 5).mul (ht.pow 9)).const_mul (N.d 5)
  simp only [zero_pow (by decide : 9 ≠ 0), mul_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hn : ξ ≠ 0 := hξ
  rw [id_eq, show power 5 = 8 by decide, zpow_ofNat, show ξ^9 = ξ^8 * ξ by ring,
    ← mul_assoc _ (ξ ^ 8) ξ, div_mul_cancel₀ _ (pow_ne_zero 8 hn), lifted]
  ring

theorem spin_limit :
    Tendsto (fun ξ : ℂ ↦ star ξ * ξ * evaluate (N.matrices 0) (N.lifted ξ))
      (𝓝[≠] 0) (𝓝 ((N.amplitude:ℂ) ^ 2)) := by
  have ht := ((N.leading_spin.star.mul N.leading_spin).add
    (N.leading_para.star.mul N.leading_para)).const_mul N.density
  rw [star_zero, zero_mul, add_zero, ← N.amplitude_sq] at ht
  refine ht.congr' ?_
  filter_upwards with ξ
  rw [N.charged_form, star_mul, star_mul]
  ring

/-- Existence for the prescribed collision normalizations and the
scalar permutation laws on the two charts. -/
def model : FourData N N.solution N.amplitude where
  M := N.matrices
  expand _ _ _ := rfl
  exchange i := by
    filter_upwards [N.exchange_zero.filter_mono nhdsWithin_le_nhds] with ξ he
    rw [he, first, evaluate_pull, N.matrices_fixed]
  reflect i z hz := by
    rw [solution, solution, N.reflect hz, ← crossing_apply, evaluate_pull, N.matrices_flip]
  vacuum i := by
    simpa only [N.vacuum_coeff] using N.vacuum_limit (N.matrices i)
  spin := N.spin_limit

theorem identify {u : Values} {g : ℝ} (D : FourData N u g) (hg : 0 ≤ g) :
    g = N.amplitude ∧ ∀ i z, z ∈ lens → u i z = N.solution i z := by
  obtain ⟨he,hu⟩ := D.unique N.model
  exact ⟨(sq_eq_sq₀ hg N.amplitude_pos.le).mp he, hu⟩

end StatMech.ThreeState.FourSpin.Normalization
