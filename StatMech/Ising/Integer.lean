module

public import StatMech.Ising.Expansion

/-! Integer partition tilts via the nonnegative character expansion of the likelihood. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V]

namespace IntegerTilt

private def char (A : Finset E) (J : E → Bool) : ℝ := ∏ e ∈ A, sign (J e)

private def Multiplicative (χ : (E → Bool) → ℝ) : Prop :=
  ∀ J K, χ (fun e ↦ J e ^^ K e) = χ J * χ K

private theorem mul_char {χ : (E → Bool) → ℝ} (hχ : Multiplicative χ) (A : Finset E) :
    Multiplicative (fun J ↦ χ J * char A J) := by
  intro J K
  simp only [hχ J K, char, sign_xor, prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

variable [Fintype E]

private def coeff (t : E → ℝ) (A : Finset E) : ℝ :=
  (∏ e ∈ A, t e) * spinSum G A / 2 ^ Fintype.card E

variable {t v : E → ℝ}

private theorem coeff_nonneg (ht : ∀ e, 0 ≤ t e) (A : Finset E) : 0 ≤ coeff G t A :=
  div_nonneg (mul_nonneg (prod_nonneg fun e _ ↦ ht e) (spinSum_nonneg G A))
    (pow_nonneg zero_le_two _)

private theorem coeff_mono (ht : ∀ e, 0 ≤ t e) (htv : ∀ e, t e ≤ v e) (A : Finset E) :
    coeff G t A ≤ coeff G v A :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun e _ ↦ ht e) fun e _ ↦ htv e) (spinSum_nonneg G A))
    (pow_nonneg zero_le_two _)

private theorem coeff_empty_pos (t : E → ℝ) : 0 < coeff G t ∅ := by
  simp only [coeff, spinSum, prod_empty, one_mul]
  exact div_pos (sum_pos (fun _ _ ↦ one_pos) univ_nonempty) (pow_pos two_pos _)

variable [DecidableEq E]

private theorem sum_likelihood_mul (t : E → ℝ) (f : (E → Bool) → ℝ) :
    ∑ J, likelihood G t J * f J =
      ∑ A : Finset E, coeff G t A * ∑ J, f J * char A J := by
  simp only [likelihood_expansion, coeff, char, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    (mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _))

private def gap (t v : E → ℝ) (m : ℕ) (J : E → Bool) : ℝ :=
  (likelihood G v J - likelihood G t J) * likelihood G t J ^ m

omit [DecidableEq E] in
private theorem gap_succ (t v : E → ℝ) (m : ℕ) (J : E → Bool) :
    gap G t v (m + 1) J = likelihood G t J * gap G t v m J := by
  rw [gap, gap, pow_succ', mul_left_comm]

private theorem gap_nonneg (ht : ∀ e, 0 ≤ t e) (htv : ∀ e, t e ≤ v e) (m : ℕ)
    (χ : (E → Bool) → ℝ) (hχ : Multiplicative χ) :
    0 ≤ ∑ J, gap G t v m J * χ J := by
  induction m generalizing χ with
  | zero =>
    simp only [gap, pow_zero, mul_one, sub_mul, sum_sub_distrib, sum_likelihood_mul]
    exact sub_nonneg.mpr (sum_le_sum fun A _ ↦
      mul_le_mul_of_nonneg_right (coeff_mono G ht htv A) (sum_xor_nonneg _ (mul_char hχ A)))
  | succ m ih =>
    simp only [gap_succ, mul_assoc, sum_likelihood_mul]
    exact sum_nonneg fun A _ ↦ mul_nonneg (coeff_nonneg G ht A)
      (by simpa only [mul_assoc] using ih _ (mul_char hχ A))

private theorem sum_gap (t v : E → ℝ) (m : ℕ) :
    ∑ J, gap G t v m J =
      (∑ J, likelihood G v J * likelihood G t J ^ m) - ∑ J, likelihood G t J ^ (m + 1) := by
  simp only [gap, sub_mul, sum_sub_distrib, pow_succ']

end IntegerTilt

open IntegerTilt

variable [Fintype E] [DecidableEq E] {t v : E → ℝ}

/-- Reverse comparison at integer tilt `m + 1` for nonnegative edge parameters. -/
theorem integer_le (ht : ∀ e, 0 ≤ t e) (htv : ∀ e, t e ≤ v e) (m : ℕ) :
    ∑ J, likelihood G t J ^ (m + 1) ≤ ∑ J, likelihood G v J * likelihood G t J ^ m := by
  rw [← sub_nonneg, ← sum_gap]
  simpa only [mul_one] using gap_nonneg G ht htv m (fun _ ↦ 1) (fun _ _ ↦ (one_mul _).symm)

/-- Strict comparison at tilt two persists at every larger integer tilt because
the empty edge set contributes a positive constant in the character expansion. -/
theorem integer_lt (ht : ∀ e, 0 ≤ t e) (htv : ∀ e, t e ≤ v e) (m : ℕ) (hm : 1 ≤ m)
    (h1 : ∑ J, likelihood G t J ^ 2 < ∑ J, likelihood G v J * likelihood G t J) :
    ∑ J, likelihood G t J ^ (m + 1) < ∑ J, likelihood G v J * likelihood G t J ^ m := by
  rw [← sub_pos, ← sum_gap]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sum_gap, sub_pos]
    simpa only [pow_one] using h1
  | succ m _ ih =>
    simp only [gap_succ, sum_likelihood_mul]
    refine sum_pos' (fun A _ ↦ mul_nonneg (coeff_nonneg G ht A)
      (gap_nonneg G ht htv m _ ?_)) ⟨∅, mem_univ _, mul_pos (coeff_empty_pos G t) ?_⟩
    · intro J K
      simp only [char, sign_xor, prod_mul_distrib]
    · simpa only [char, prod_empty, mul_one] using ih

end StatMech.Tilt
