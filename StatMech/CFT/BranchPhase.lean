module

public import StatMech.CFT.Doublets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The principal sheets of the first exchange

The change of cross-ratio sends a point below the real axis to the upper half-plane.
Its principal logarithm picks up +πi below and −πi above. This determines the actual
phases of the three pairs without assuming the exchange law for their continuation.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Real

namespace StatMech.ThreeState.FourSpin
open Channel Concrete

variable {z : ℂ}

private theorem nonzero (hz : z.im ≠ 0) : z ≠ 0 ∧ 1 - z ≠ 0 := by
  constructor
  · rintro rfl
    exact hz rfl
  · intro h
    rw [← sub_eq_zero.mp h] at hz
    exact hz rfl

/-- The imaginary parts of the numerator and denominator of −z/(1−z) coincide.
Their principal arguments therefore differ by less than π. -/
private theorem log_flip (hz : z.im ≠ 0) :
    Complex.log (flip z) = Complex.log (-z) - Complex.log (1 - z) := by
  obtain ⟨hn, hw⟩ := nonzero hz
  have he : Complex.exp (Complex.log (-z) - Complex.log (1 - z)) = flip z := by
    rw [Complex.exp_sub, Complex.exp_log (neg_ne_zero.mpr hn), Complex.exp_log hw,
      flip, ← neg_sub 1 z, div_neg, neg_div]
  have ha : (-z).arg - (1 - z).arg ∈ Set.Ioc (-π) π := by
    rcases hz.lt_or_gt with hi | hi
    · have h₁ := Complex.arg_nonneg_iff.mpr (show 0 ≤ (-z).im by simp [hi.le])
      have h₂ := Complex.arg_nonneg_iff.mpr (show 0 ≤ (1 - z).im by simp [hi.le])
      have h₃ : (1 - z).arg < π := Complex.arg_lt_pi_iff.mpr (.inr (by simp [hz]))
      exact ⟨by linarith, by linarith [Complex.arg_le_pi (-z)]⟩
    · have h₁ := Complex.arg_neg_iff.mpr (show (-z).im < 0 by simp [hi])
      have h₂ := Complex.arg_neg_iff.mpr (show (1 - z).im < 0 by simp [hi])
      exact ⟨by linarith [Complex.neg_pi_lt_arg (-z)],
        by linarith [Complex.neg_pi_lt_arg (1 - z)]⟩
  rw [← he]
  apply Complex.log_exp
  · simpa only [Complex.sub_im, Complex.log_im] using ha.1
  · simpa only [Complex.sub_im, Complex.log_im] using ha.2

private theorem chart_phase (q : Channel) {k : ℤ} (hz : z.im ≠ 0)
    (hk : (-z).arg = z.arg + k * π) {r h : ℂ}
    (hr : (order q : ℂ) / 15 = r) (hh : 2 / 15 + r = h) :
    (1 - z) ^ (-2 / 15 : ℂ) * chart q (flip z) =
      spinRotation (k * order q) * (z ^ r * crossed h (residual q) z) := by
  obtain ⟨hn, hw⟩ := nonzero hz
  have hf : flip z ≠ 0 := div_ne_zero hn (by rwa [← neg_sub 1 z, neg_ne_zero])
  have hl : Complex.log (-z) = Complex.log z + k * (π * Complex.I) := by
    rw [Complex.log, Complex.log, norm_neg, hk]
    push_cast
    ring
  suffices he : (1 - z) ^ (-2 / 15 : ℂ) * (flip z) ^ r =
      spinRotation (k * order q) * z ^ r * (1 - z) ^ (-h) by
    rw [chart, hr, crossed, ← mul_assoc, he]
    ring
  rw [spinRotation, Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hf,
    Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, log_flip hz, hl]
  congr 1
  rw [← hh, ← hr, Int.cast_mul]
  ring

private theorem neutral_phase :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : ℤ, z.im ≠ 0 → (-z).arg = z.arg + k * π →
      (1 - z) ^ (-2 / 15 : ℂ) * chart vacuum (flip z) =
        spinRotation (k * -2) * altVacuum z ∧
      (1 - z) ^ (-2 / 15 : ℂ) * chart energy (flip z) =
        spinRotation (k * 4) * altEnergy z := by
  filter_upwards [altVacuum_crossed, altEnergy_crossed] with z hv he
  intro k hz hk
  rw [hv, he]
  exact ⟨chart_phase vacuum hz hk (by norm_num [order, index, scaledWeight]) (by norm_num),
    chart_phase energy hz hk (by norm_num [order, index, scaledWeight]) (by norm_num)⟩

private theorem neutral_rotation (x : Doublet) :
    p • R x = (spinRotation (-2) * x.1, -(spinRotation 4 * x.2)) := by
  have h : p * spinRotation (-1) = -spinRotation 4 := by
    rw [p, ← spinRotation_add, ← spinRotation_add_fifteen, spinRotation_eq_iff]
    decide
  apply Prod.ext
  · change p * (spinRotation 8 * x.1) = _
    rw [p, ← mul_assoc, ← spinRotation_add]
    rfl
  · change p * (spinRotation (-1) * x.2) = _
    rw [← mul_assoc, h, neg_mul]

/-- On the lower half-disk the regular pair at the flipped point comes from the
alternating pair by the positive exchange. -/
theorem regular_lower :
    ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      (1 - z) ^ (-2 / 15 : ℂ) • regularPair (flip z) = p • R (alternatePair z) := by
  filter_upwards [neutral_phase] with z hz
  intro hi
  obtain ⟨hv, he⟩ := hz 1 hi.ne (by simpa using Complex.arg_neg_eq_arg_add_pi_of_im_neg hi)
  rw [neutral_rotation]
  apply Prod.ext <;>
    simp only [regularPair, alternatePair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_neg, hv, he, one_mul]

private theorem undo_rotation (m : ℤ) (a : ℂ) :
    spinRotation m * (spinRotation (-1 * m) * a) = a := by
  rw [← mul_assoc, ← spinRotation_add, neg_one_mul, add_neg_cancel]
  simp [spinRotation]

/-- Above the real axis the exchange is reversed. -/
theorem regular_upper :
    ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im →
      alternatePair z = p • R ((1 - z) ^ (-2 / 15 : ℂ) • regularPair (flip z)) := by
  filter_upwards [neutral_phase] with z hz
  intro hi
  obtain ⟨hv, he⟩ := hz (-1) hi.ne' (by
    simpa [sub_eq_add_neg] using Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi)
  rw [neutral_rotation]
  apply Prod.ext <;>
    simp only [regularPair, alternatePair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [hv, undo_rotation]
  · rw [mul_neg, he, mul_neg, neg_neg, undo_rotation]

/-- Below the real axis the charged pair carries the diagonal phases of the
parafermion and spin channels, in that order. -/
theorem charged_lower :
    ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      (1 - z) ^ (-2 / 15 : ℂ) • chargedPair (flip z) = R (chargedPair z) := by
  filter_upwards [crossed_spin, crossed_parafermion] with z hs hp
  intro hi
  have hk : (-z).arg = z.arg + (1 : ℤ) * π := by
    simpa using Complex.arg_neg_eq_arg_add_pi_of_im_neg hi
  have h₁ := chart_phase parafermion hi.ne hk (r := (order parafermion : ℂ) / 15)
    (h := 2 / 3) rfl (by norm_num [order, index, scaledWeight])
  have h₂ := chart_phase spin hi.ne hk (r := (order spin : ℂ) / 15)
    (h := 1 / 15) rfl (by norm_num [order, index, scaledWeight])
  rw [one_mul, hp] at h₁
  rw [one_mul, hs] at h₂
  exact Prod.ext h₁ h₂

end StatMech.ThreeState.FourSpin
