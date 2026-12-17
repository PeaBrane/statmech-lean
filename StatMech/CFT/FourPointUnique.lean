module

public import StatMech.CFT.UnitaryCrossing
public import StatMech.CFT.LensPairing
public import StatMech.CFT.PairingRigidity
import Mathlib.Tactic.FinCases

/-!
# Uniqueness from scalar symmetries and the two vacuum limits

The inputs are scalar expansions on the overlap, reflection there,
exchange on the local cover and normalized collision limits. Scalar
symmetries force matrix covariance. Two vacuum entries determine all
three pairings. The spin limit then fixes the squared coupling.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace StatMech.ThreeState.FourSpin
open Concrete

def evaluate (M : Pairing) (x : Paths) := star x ⬝ᵥ (M *ᵥ x)

theorem evaluate_pull (P M : Pairing) (x : Paths) :
    evaluate M (P *ᵥ x) = evaluate (star P * M * P) x := by
  simp only [evaluate, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem evaluate_smul (M : Pairing) (x : Paths) (c : ℂ) :
    evaluate M (c • x) = star c * c * evaluate M x := by
  simp only [evaluate, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, mul_assoc, mul_left_comm]

theorem evaluate_six (M : Pairing) (ξ : ℂ) :
    evaluate M (fun i ↦ six i ξ) = sixPairing M ξ := by
  simp [evaluate, Matrix.mulVec, dotProduct, sixPairing, mul_sum, mul_assoc]

namespace Normalization
variable (N : Normalization)

theorem lifted_injective (M P : Pairing)
    (h : ∀ᶠ ξ in 𝓝[≠] (0:ℂ), evaluate M (N.lifted ξ) = evaluate P (N.lifted ξ)) : M = P := by
  let D := Matrix.diagonal N.d
  have hd (ξ : ℂ) : N.lifted ξ = D *ᵥ (fun i ↦ six i ξ) := by
    funext i
    exact (Matrix.mulVec_diagonal N.d (fun j ↦ six j ξ) i).symm
  have he : star D * M * D = star D * P * D := by
    apply (six_pairing_eq_iff _ _).mp
    simpa only [hd, evaluate_pull, evaluate_six] using h
  apply Matrix.ext
  intro i j
  have hij := Matrix.ext_iff.mpr he i j
  simp only [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply] at hij
  exact mul_left_cancel₀ (star_ne_zero.mpr (N.nz i)) (mul_right_cancel₀ (N.nz j) hij)

/-- Isolate the vacuum component by removing the common leading pole. -/
theorem vacuum_vector :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 2 • N.lifted ξ) (𝓝[≠] 0) (𝓝 (Pi.single 0 (N.d 0))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hi : ∀ j, 0 ≤ power j + 2 := by decide
  have ht : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (((six_leading i).mul (ht.zpow₀ (power i + 2) (.inr (hi i)))).const_mul (N.d i))
  have hv : N.d i * (1 * (0:ℂ) ^ (power i + 2)) = (Pi.single 0 (N.d 0) : Paths) i := by
    by_cases h : i = 0
    · subst i
      simp [show power 0 + 2 = 0 by decide]
    have hn : ∀ j, j ≠ 0 → power j + 2 ≠ 0 := by decide
    simp [h, zero_zpow _ (hn i h)]
  rw [hv] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hn : ξ ≠ 0 := hξ
  simp only [id_eq, lifted, Pi.smul_apply, smul_eq_mul, zpow_add₀ hn, zpow_ofNat]
  rw [← mul_assoc _ (ξ ^ power i), div_mul_cancel₀ _ (zpow_ne_zero _ hn)]
  ring

theorem vacuum_limit (M : Pairing) :
    Tendsto (fun ξ : ℂ ↦ star (ξ ^ 2) * ξ ^ 2 * evaluate M (N.lifted ξ))
      (𝓝[≠] 0) (𝓝 (star (N.d 0) * (M 0 0 * N.d 0))) := by
  have hc : Continuous (evaluate M) := by
    unfold evaluate
    fun_prop
  have ht := (hc.tendsto _).comp N.vacuum_vector
  have he : evaluate M (Pi.single 0 (N.d 0)) = star (N.d 0) * (M 0 0 * N.d 0) := by
    simp [evaluate, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (starRingEnd ℂ)]
  rw [he] at ht
  simpa only [Function.comp_def, evaluate_smul] using ht

end Normalization

abbrev Values := Fin 3 → ℂ → ℂ

/-- The three pairings in the order charged, alternating, regular.
Only scalar laws are imposed. The first-exchange laws concern the analytic
continuations on the cover and the reflection laws use the open overlap. -/
structure FourData (N : Normalization) (u : Values) (g : ℝ) where
  M : Fin 3 → Pairing
  expand : ∀ i z, z ∈ lens → u i z = evaluate (M i) (N.column z)
  exchange : ∀ i : Fin 3, ∀ᶠ ξ in 𝓝[≠] (0:ℂ),
    evaluate (M i) ((1 - ξ ^ 15)^(-2/15 : ℂ) • N.lifted (halfRoot ξ)) =
      evaluate (M (![0,2,1] i)) (N.lifted ξ)
  reflect : ∀ i : Fin 3, ∀ z ∈ lens, u i (1-z) = u (![2,1,0] i) z
  vacuum : ∀ i : Fin 3, Tendsto
    (fun ξ : ℂ ↦ star (ξ ^ 2) * ξ ^ 2 * evaluate (M i) (N.lifted ξ)) (𝓝[≠] 0)
    (𝓝 (if i = 0 then 0 else 1))
  spin : Tendsto (fun ξ : ℂ ↦ star ξ * ξ * evaluate (M 0) (N.lifted ξ))
    (𝓝[≠] 0) (𝓝 ((g:ℂ) ^ 2))

namespace FourData
variable {N : Normalization} {u v : Values} {g g' : ℝ} (D : FourData N u g)

theorem covariant : Covariant (D.M 0) (D.M 1) (D.M 2) := by
  have hr (i : Fin 3) : star ThreeState.exchange * D.M i * ThreeState.exchange =
      D.M (![0,2,1] i) := by
    apply N.lifted_injective
    filter_upwards [D.exchange i, N.exchange_zero.filter_mono nhdsWithin_le_nhds] with ξ he hx
    rw [hx, first, evaluate_pull] at he
    exact he
  have hh (i : Fin 3) : star crossing * D.M i * crossing = D.M (![2,1,0] i) := by
    apply weighted_lens_pairing_injective N.d N.nz
    intro z hz
    have he := D.reflect i z hz
    rw [D.expand _ _ (lens_reflect hz), D.expand _ _ hz, N.reflect hz,
      ← crossing_apply, evaluate_pull] at he
    exact he
  exact ⟨hr 0, hr 1, hr 2, hh 0, hh 1⟩

theorem matrix_unique (E : FourData N v g') : D.M = E.M := by
  have hv (i : Fin 3) : D.M i 0 0 = E.M i 0 0 := by
    have he := (tendsto_nhds_unique (N.vacuum_limit (D.M i)) (D.vacuum i)).trans
      (tendsto_nhds_unique (N.vacuum_limit (E.M i)) (E.vacuum i)).symm
    exact mul_right_cancel₀ (N.nz 0) (mul_left_cancel₀ (star_ne_zero.mpr (N.nz 0)) he)
  obtain ⟨h0,h1,h2⟩ := D.covariant.vacuum_ext E.covariant (hv 0) (hv 1)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

include D in
theorem unique (E : FourData N v g') :
    g ^ 2 = g' ^ 2 ∧ ∀ i z, z ∈ lens → u i z = v i z := by
  have hm := D.matrix_unique E
  constructor
  · have h := D.spin
    rw [hm] at h
    exact_mod_cast tendsto_nhds_unique h E.spin
  intro i z hz
  rw [D.expand i z hz, E.expand i z hz, hm]

end FourData
end StatMech.ThreeState.FourSpin
