module

public import StatMech.CFT.SixPairing
public import StatMech.Analysis.Pfaff
import Mathlib.Tactic.FinCases

/-!
# First exchange of the six local functions

The lift of the change of coordinates is fixed by its derivative exp(πi/15)
at zero. Its square is the deck rotation. The identities here are local
identities in this chart, with no hypothesis on a physical braid action.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.FourSpin
open Channel

private theorem near : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ∈ Complex.slitPlane :=
  (show ContinuousAt (fun z : ℂ ↦ 1 - z) 0 by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem complement {z : ℂ} (hs : 1 - z ∈ Complex.slitPlane) :
    1 - flip z = (1 - z)⁻¹ := by
  have hn := Complex.slitPlane_ne_zero hs
  rw [flip, ← neg_sub 1 z]
  field_simp
  ring

theorem crossed_twice (h : ℂ) (f : ℂ → ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed h (crossed h f) z = f z := by
  filter_upwards [near] with z hs
  have hn := Complex.slitPlane_ne_zero hs
  have he : flip (flip z) = z := by
    rw [flip, ← neg_sub 1 (flip z), complement hs, flip, ← neg_sub 1 z]
    field_simp
  rw [crossed, crossed, complement hs, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs),
    he, ← mul_assoc, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl hn)), one_mul]

theorem crossed_neutral (q : Channel) (h ε : ℂ) (he : ε ^ 2 = 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed h (neutral q h ε) z = ε * neutral q h ε z := by
  filter_upwards [crossed_twice h (residual q)] with z hz
  unfold neutral crossed at *
  linear_combination hz / 2 - residual q z / 2 * he

private theorem charged (q : Channel) (h : ℂ)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), gauss q z =
      (1-z)^(-(h + 2 * exponent q)) * gauss q (flip z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed h (residual q) z = residual q z := by
  filter_upwards [near, hp] with z hs hz
  have hn := Complex.slitPlane_ne_zero hs
  rw [crossed, residual, residual, complement hs,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs), ← Complex.cpow_neg, hz,
    ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn]
  ring_nf

theorem crossed_spin :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed (1/15) (residual spin) z = residual spin z := by
  apply charged
  have hp := gauss_pfaff (a := b spin) (b := a spin) (c := c spin)
    (fun n ↦ (parameters spin n).2.2)
  rw [show c spin - a spin = a spin by norm_num [a, c]] at hp
  have hs : ordinaryHypergeometric (b spin) (a spin) (c spin) = gauss spin := by
    funext z
    rw [gauss, ordinaryHypergeometric, ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]
  rw [hs, show b spin = 1/15 + 2 * exponent spin by norm_num [b, exponent]] at hp
  exact hp

theorem crossed_parafermion :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed (2/3) (residual parafermion) z = residual parafermion z := by
  apply charged
  have hp := gauss_pfaff (a := a parafermion) (b := b parafermion) (c := c parafermion)
    (fun n ↦ (parameters parafermion n).2.2)
  rw [show c parafermion - b parafermion = b parafermion by norm_num [b, c]] at hp
  rw [show (2:ℂ)/3 + 2 * exponent parafermion = a parafermion by norm_num [a, exponent]]
  exact hp

def halfRoot (ξ : ℂ) := spinRotation 1 * ξ * (1 - ξ ^ 15)^(-1/15 : ℂ)

theorem halfRoot_deriv : HasDerivAt halfRoot (spinRotation 1) 0 := by
  have h := (((hasDerivAt_id' (0:ℂ)).pow 15).const_sub 1).cpow_const
    (c := (-1/15:ℂ)) (by simp)
  have hd := ((hasDerivAt_id' (0:ℂ)).const_mul (spinRotation 1)).mul h
  simp [Pi.pow_apply, Pi.mul_def] at hd
  exact hd

theorem halfRoot_pow (ξ : ℂ) : halfRoot ξ ^ 15 = flip (ξ ^ 15) := by
  have hr : spinRotation 15 = -1 := by
    simpa [show spinRotation 0 = 1 by simp [spinRotation]] using spinRotation_add_fifteen 0
  rw [halfRoot, mul_pow, mul_pow, spinRotation_pow, show ((15:ℕ):ℤ) * 1 = 15 by decide, hr,
    ← Complex.cpow_mul_nat, show (-1/15:ℂ) * (↑(15:ℕ):ℂ) = -1 by norm_num,
    Complex.cpow_neg_one, flip, ← neg_sub 1 (ξ ^ 15), div_eq_mul_inv, inv_neg]
  ring

private theorem root_tendsto : Tendsto (fun ξ : ℂ ↦ ξ ^ 15) (𝓝 0) (𝓝 0) := by
  simpa using (show ContinuousAt (fun ξ : ℂ ↦ ξ ^ 15) 0 by fun_prop).tendsto

theorem halfRoot_twice : ∀ᶠ ξ in 𝓝 (0 : ℂ), halfRoot (halfRoot ξ) = deck * ξ := by
  filter_upwards [root_tendsto.eventually near] with ξ hs
  have hn := Complex.slitPlane_ne_zero hs
  rw [halfRoot, halfRoot_pow, complement hs, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs),
    halfRoot, deck, show (2:ℤ) = 1 + 1 by decide, spinRotation_add]
  have h : (1 - ξ ^ 15)^(-1/15 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn)
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ ((1 - ξ ^ 15)^(-1/15 : ℂ))⁻¹,
    mul_inv_cancel₀ h, mul_one]

private def basePower (i : Fin 6) : ℤ := power i - 15 * (offset i : ℤ)
private def baseWeight (i : Fin 6) : ℂ := (basePower i + 2) / 15
private def parity (i : Fin 6) : ℂ := if i = 1 ∨ i = 3 then -1 else 1

private theorem crossed_scale {f : ℂ → ℂ} {h ε : ℂ} (k : ℂ)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), crossed h f z = ε * f z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed h (fun w ↦ k * f w) z = ε * (k * f z) := by
  filter_upwards [he] with z hz
  unfold crossed at *
  linear_combination k * hz

private theorem part_crossed (i : Fin 6) :
    ∀ᶠ z in 𝓝 (0 : ℂ), crossed (baseWeight i) (part i) z = parity i * part i z := by
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · rw [show baseWeight 0 = 0 by
      rw [baseWeight, show basePower 0 = -2 by decide]; norm_num]
    exact crossed_neutral vacuum 0 1 (by norm_num)
  · rw [show baseWeight 1 = 0 by
      rw [baseWeight, show basePower 1 = -2 by decide]; norm_num]
    exact crossed_scale 2106 (crossed_neutral vacuum 0 (-1) (by norm_num))
  · rw [show baseWeight 2 = 2/5 by
      rw [baseWeight, show basePower 2 = 4 by decide]; norm_num]
    exact crossed_neutral energy (2/5) 1 (by norm_num)
  · rw [show baseWeight 3 = 2/5 by
      rw [baseWeight, show basePower 3 = 4 by decide]; norm_num]
    exact crossed_scale 21 (crossed_neutral energy (2/5) (-1) (by norm_num))
  · rw [show baseWeight 4 = 1/15 by
      rw [baseWeight, show basePower 4 = -1 by decide]; norm_num]
    filter_upwards [crossed_spin] with z hz
    exact hz.trans (one_mul _).symm
  · rw [show baseWeight 5 = 2/3 by
      rw [baseWeight, show basePower 5 = 8 by decide]; norm_num]
    filter_upwards [crossed_parafermion] with z hz
    exact hz.trans (one_mul _).symm

private theorem signed_rotation (i : Fin 6) : spinRotation (basePower i) * parity i = phase i := by
  unfold parity phase
  split
  · rw [mul_neg_one, ← spinRotation_add_fifteen, spinRotation_eq_iff]
    rename_i hi
    rcases hi with rfl | rfl <;> decide
  · rw [mul_one, spinRotation_eq_iff]
    rename_i hi
    revert hi
    fin_cases i <;> decide

private theorem lift_power (i : Fin 6) (ξ : ℂ) (hn : 1 - ξ ^ 15 ≠ 0) :
    (1 - ξ ^ 15)^(-2/15 : ℂ) * halfRoot ξ ^ basePower i =
      spinRotation (basePower i) * ξ ^ basePower i * (1 - ξ ^ 15)^(-baseWeight i) := by
  have hr : spinRotation 1 ^ basePower i = spinRotation (basePower i) := by
    rw [spinRotation, ← Complex.exp_int_mul, Int.cast_one, one_mul, spinRotation]
  rw [halfRoot, mul_zpow, mul_zpow, hr, ← Complex.cpow_mul_int, mul_left_comm,
    ← Complex.cpow_add _ _ hn, baseWeight]
  ring_nf

/-- The normalized counterclockwise first exchange on every channel,
including the sign of the two odd neutral components. -/
theorem six_half (i : Fin 6) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), (1 - ξ ^ 15)^(-2/15 : ℂ) * six i (halfRoot ξ) = phase i * six i ξ := by
  filter_upwards [root_tendsto.eventually near, root_tendsto.eventually (part_crossed i)]
    with ξ hs he
  change _ * (halfRoot ξ ^ basePower i * part i (halfRoot ξ ^ 15)) =
    phase i * (ξ ^ basePower i * part i (ξ ^ 15))
  rw [← mul_assoc, lift_power i ξ (Complex.slitPlane_ne_zero hs), halfRoot_pow,
    mul_assoc, ← crossed, he, ← signed_rotation]
  ring

theorem six_exchange :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), (fun i ↦ (1 - ξ ^ 15)^(-2/15 : ℂ) * six i (halfRoot ξ)) =
      first (fun i ↦ six i ξ) := by
  filter_upwards [eventually_all.mpr six_half] with ξ he
  funext i
  rw [first_apply, he]

variable (M N : Matrix (Fin 6) (Fin 6) ℂ)

/-- Include the two external factors, one from each side of the pairing. -/
def pairedExchange (ξ : ℂ) :=
  let u := (1 - ξ ^ 15)^(-2/15 : ℂ)
  star u * u * sixPairing M (halfRoot ξ)

theorem pairedExchange_eq :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), pairedExchange M ξ = sixPairing (star exchange * M * exchange) ξ := by
  filter_upwards [eventually_all.mpr six_half] with ξ he
  simp only [pairedExchange, sixPairing, Finset.mul_sum, exchange, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi := congrArg star (he i)
  simp only [star_mul] at hi
  linear_combination
    (1 - ξ ^ 15)^(-2/15 : ℂ) * M i j * six j (halfRoot ξ) * hi +
    star (six i ξ) * star (phase i) * M i j * he j

theorem pairedExchange_iff :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), pairedExchange M ξ = sixPairing N ξ) ↔
      star exchange * M * exchange = N := by
  rw [← six_pairing_eq_iff]
  apply Filter.eventually_congr
  filter_upwards [((pairedExchange_eq M).filter_mono nhdsWithin_le_nhds)] with ξ he
  rw [he]

theorem six_even_iff :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), pairedExchange M ξ = sixPairing M ξ) ↔
      ∀ i j, M i j ≠ 0 → i = j :=
  (pairedExchange_iff M M).trans (exchange_conj_iff M)

theorem six_odd_iff :
    (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), pairedExchange M ξ = -sixPairing M ξ) ↔
      ∀ i j, M i j ≠ 0 → Opposite i j := by
  have h (ξ : ℂ) : -sixPairing M ξ = sixPairing (-M) ξ := by
    simp only [sixPairing, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  simp_rw [h]
  exact (pairedExchange_iff M (-M)).trans (exchange_conj_neg_iff M)

end StatMech.ThreeState.FourSpin
