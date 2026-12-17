module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

/-!
The six-channel exchange spectrum for four three-state chiral spins.
All calculations concern the specified path basis. Identifying a physical
braid representation with this exchange matrix remains a separate input.
-/
@[expose] public section
noncomputable section
open scoped Real Matrix

namespace StatMech.ThreeState

/-- Fifteen times each channel weight, ordered by the two neutral doublets
followed by the two charged channels. -/
def scaledWeight : Fin 6 → ℤ := ![0, 45, 6, 21, 1, 10]

/-- Rotation by an integral multiple of π/15. -/
def spinRotation (m : ℤ) : ℂ := Complex.exp (m * (π * Complex.I / 15))

theorem spinRotation_eq_iff (m n : ℤ) :
    spinRotation m = spinRotation n ↔ (m - n) % 30 = 0 := by
  have hn : (π * Complex.I / 15 : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [spinRotation, spinRotation, Complex.exp_eq_exp_iff_exists_int,
    ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have he : (m : ℂ) - n = 30 * k := by
      apply mul_right_cancel₀ hn
      rw [sub_mul, hk]
      ring
    exact_mod_cast he
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have he : (m : ℂ) - n = 30 * k := by exact_mod_cast hk
    rw [sub_eq_iff_eq_add.mp he]
    ring

theorem spinRotation_add (m n : ℤ) :
    spinRotation (m + n) = spinRotation m * spinRotation n := by
  rw [spinRotation, spinRotation, spinRotation, Int.cast_add, add_mul, Complex.exp_add]

theorem spinRotation_pow (m : ℤ) (k : ℕ) :
    spinRotation m ^ k = spinRotation (k * m) := by
  rw [spinRotation, spinRotation, ← Complex.exp_nat_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

theorem spinRotation_add_fifteen (m : ℤ) : spinRotation (m + 15) = -spinRotation m := by
  rw [spinRotation_add]
  have h : spinRotation 15 = -1 := by
    rw [spinRotation, Int.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (15 : ℂ) ≠ 0),
      Complex.exp_pi_mul_I]
  rw [h, mul_neg_one]

/-- Counterclockwise exchange scalar including both external spin weights. -/
def phase (i : Fin 6) : ℂ := spinRotation (scaledWeight i - 2)

theorem phase_eq_exp (i : Fin 6) :
    phase i = Complex.exp (π * Complex.I * ((scaledWeight i : ℂ) / 15 - 2 * (1 / 15))) := by
  rw [phase, spinRotation, Int.cast_sub, Int.cast_ofNat]
  congr 1
  ring

theorem norm_phase (i : Fin 6) : ‖phase i‖ = 1 := by
  rw [phase, spinRotation, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem phase_ne_zero (i : Fin 6) : phase i ≠ 0 := Complex.exp_ne_zero _

theorem phase_injective : Function.Injective phase := by
  have h : ∀ i j : Fin 6,
      (scaledWeight i - 2 - (scaledWeight j - 2)) % 30 = 0 → i = j := by decide
  exact fun i j he ↦ h i j ((spinRotation_eq_iff _ _).mp he)

/-- The only ordered pairs of channels with opposite exchange phases. -/
def Opposite (i j : Fin 6) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

instance (i j : Fin 6) : Decidable (Opposite i j) := by
  unfold Opposite
  infer_instance

theorem phase_eq_neg_iff (i j : Fin 6) : phase i = -phase j ↔ Opposite i j := by
  have h : ∀ i j : Fin 6,
      (scaledWeight i - 2 - (scaledWeight j - 2 + 15)) % 30 = 0 ↔ Opposite i j := by decide
  rw [phase, phase, ← spinRotation_add_fifteen, spinRotation_eq_iff, h]

theorem phase_sq_eq_iff (i j : Fin 6) : phase i ^ 2 = phase j ^ 2 ↔ i = j ∨ Opposite i j := by
  rw [sq_eq_sq_iff_eq_or_eq_neg, phase_injective.eq_iff, phase_eq_neg_iff]

/-- The central twist for three spin inputs with spin output. -/
def twist : ℂ := Complex.exp (-(4 * Real.pi * Complex.I) / 15)

theorem twist_eq_spinRotation : twist = spinRotation (-4) := by
  rw [twist, spinRotation, Int.cast_neg, Int.cast_ofNat]
  congr 1
  ring

/-- The spin phase and any one other channel violate the scalar twist constraint
for a one-dimensional charge sector. -/
theorem phase_twist_ne (i : Fin 6) : phase 4 ^ 2 * (phase i ^ 2) ^ 2 ≠ twist := by
  have h : ∀ i : Fin 6,
      (2 * (scaledWeight 4 - 2) + 2 * (2 * (scaledWeight i - 2)) - (-4)) % 30 ≠ 0 :=
    by decide
  unfold phase
  rw [spinRotation_pow, spinRotation_pow, spinRotation_pow, ← spinRotation_add,
    twist_eq_spinRotation, ne_eq, spinRotation_eq_iff]
  exact h i

/-- The determinant condition for a three-dimensional braid orbit cannot hold
when its eigenvalues are the spin exchange scalar and one opposite pair. -/
theorem opposite_det_obstruction {i j : Fin 6} (h : Opposite i j) :
    (phase 4 * phase i * phase j) ^ 6 ≠ twist ^ 3 := by
  have hn : ∀ i j : Fin 6, Opposite i j →
      (6 * (scaledWeight 4 - 2 + (scaledWeight i - 2) + (scaledWeight j - 2)) -
        3 * (-4)) % 30 ≠ 0 := by decide
  unfold phase
  rw [twist_eq_spinRotation, ← spinRotation_add, ← spinRotation_add, spinRotation_pow,
    spinRotation_pow, ne_eq, spinRotation_eq_iff]
  exact hn i j h

/-- The first exchange generator in the pair path basis. -/
def exchange : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal phase

theorem exchange_unitary : exchange ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', exchange, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp [Complex.conj_mul', norm_phase]

theorem exchange_mulVec (v : Fin 6 → ℂ) (i : Fin 6) :
    (exchange *ᵥ v) i = phase i * v i :=
  Matrix.mulVec_diagonal phase v i

/-- A scalar coefficient transforms by the ratio of the right and left phases. -/
theorem phase_pairing_iff (k : ℕ) (i j : Fin 6) (c a : ℂ) :
    star (phase i ^ k) * c * phase j ^ k = a * c ↔ c ≠ 0 → a * phase i ^ k = phase j ^ k := by
  by_cases hc : c = 0
  · simp [hc]
  have hu : phase i ^ k * star (phase i ^ k) = 1 := by
    rw [star_pow, ← mul_pow]
    simp [Complex.mul_conj', norm_phase]
  rw [← mul_right_inj' (pow_ne_zero k (phase_ne_zero i)), ← mul_assoc, ← mul_assoc, hu,
    one_mul, ← mul_assoc, mul_comm (phase i ^ k) a, mul_comm c, mul_left_inj' hc, eq_comm]
  exact ⟨fun h _ ↦ h, fun h ↦ h hc⟩

variable (M : Matrix (Fin 6) (Fin 6) ℂ)

theorem exchange_pow_conj_iff (k : ℕ) (a : ℂ) :
    star (exchange ^ k) * M * exchange ^ k = a • M ↔
      ∀ i j, M i j ≠ 0 → a * phase i ^ k = phase j ^ k := by
  rw [← Matrix.ext_iff, exchange, Matrix.diagonal_pow, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, Pi.pow_apply,
    Matrix.smul_apply, smul_eq_mul, phase_pairing_iff]

/-- Exchange-invariant pairings are diagonal. -/
theorem exchange_conj_iff :
    star exchange * M * exchange = M ↔ ∀ i j, M i j ≠ 0 → i = j := by
  simpa only [pow_one, one_smul, one_mul, phase_injective.eq_iff] using exchange_pow_conj_iff M 1 1

/-- An exchange-odd pairing is supported on the off-diagonals of the two doublets. -/
theorem exchange_conj_neg_iff :
    star exchange * M * exchange = -M ↔ ∀ i j, M i j ≠ 0 → Opposite i j := by
  simpa only [pow_one, neg_one_smul, neg_one_mul, neg_eq_iff_eq_neg, phase_eq_neg_iff]
    using exchange_pow_conj_iff M 1 (-1)

/-- A full loop permits the two entire doublets and the two singleton diagonals. -/
theorem exchange_sq_conj_iff :
    star (exchange ^ 2) * M * exchange ^ 2 = M ↔
      ∀ i j, M i j ≠ 0 → i = j ∨ Opposite i j := by
  simpa only [one_smul, one_mul, phase_sq_eq_iff] using exchange_pow_conj_iff M 2 1

end StatMech.ThreeState
