module

public import StatMech.RandomCurrent.Torus
public import StatMech.RandomCurrent.InfraredGrid
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! Character orthogonality on the even torus, for the finite Green kernel of ADCS §3.3. -/
@[expose] public section
noncomputable section
open Finset
open scoped Real RealInnerProductSpace
namespace StatMech.RandomCurrent.Torus
open Box NearestNeighbor

variable {n : ℕ} [NeZero n]

private def phase (x y : Fin (2 * n)) : ℂ :=
  ((x.val : ℂ) - y.val) / ((2 * n : ℕ) : ℂ) * (2 * π * Complex.I)

private theorem phase_ne_one {x y : Fin (2 * n)} (hxy : x ≠ y) :
    Complex.exp (phase x y) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hp : (2 : ℂ) * π * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hN : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hz := (div_eq_iff hN).mp (mul_right_cancel₀ hp hk)
  have hd : ((2 * n : ℕ) : ℤ) ∣ ((x.val : ℤ) - y.val) := by
    refine ⟨k, ?_⟩
    rw [mul_comm _ k]
    exact_mod_cast hz
  have hmod := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
  exact hxy (Fin.ext (hmod.eq_of_lt_of_lt y.isLt x.isLt).symm)

private theorem phase_pow (x y : Fin (2 * n)) :
    Complex.exp (phase x y) ^ (2 * n) = 1 := by
  rw [← Complex.exp_nat_mul, phase, ← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (2 * n)))]
  simpa only [Int.cast_sub, Int.cast_natCast] using
    Complex.exp_int_mul_two_pi_mul_I ((x.val : ℤ) - y.val)

private theorem sum_phase_zero {x y : Fin (2 * n)} (hxy : x ≠ y) :
    ∑ j ∈ Ico (-(n : ℤ)) n, Complex.exp (j * phase x y) = 0 := by
  have h := geom_sum_mul (Complex.exp (phase x y)) (2 * n)
  rw [phase_pow, sub_self] at h
  have hsum := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (phase_ne_one hxy))
  calc
    _ = ∑ i ∈ range (2 * n),
        Complex.exp (phase x y) ^ i * Complex.exp (-n * phase x y) := by
      symm
      refine sum_bij (fun i _ => (i : ℤ) - n) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_range] at hi
        rw [mem_Ico]
        omega
      · intro i _ j _ hij
        omega
      · intro j hj
        rw [mem_Ico] at hj
        exact ⟨(j + n).toNat, mem_range.mpr (by omega), by omega⟩
      · intro i _
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = 0 := by rw [← sum_mul, hsum, zero_mul]

private theorem sum_exp_zero {x y : Vertex (2 * n)} (hxy : x ≠ y) :
    ∑ k ∈ frequencies 3 n,
      Complex.exp ((2 * π * ⟪mode n k, embed (coord x - coord y)⟫ : ℝ) * Complex.I) = 0 := by
  let f := fun (i : Fin 3) (j : ℤ) => Complex.exp ((j : ℂ) * phase (x i) (y i))
  have hprod (k : Fin 3 → ℤ) :
      Complex.exp ((2 * π * ⟪mode n k, embed (coord x - coord y)⟫ : ℝ) * Complex.I) =
        ∏ i, f i (k i) := by
    unfold f
    rw [← Complex.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, Real.inner_apply, mode, embed,
      Pi.sub_apply, coord, mul_sum, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold phase
    push_cast
    ring
  simp_rw [hprod]
  unfold frequencies
  rw [sum_prod_piFinset]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact prod_eq_zero (mem_univ i) (sum_phase_zero hi)

/-- Full Fourier sum for the side-`2n` torus, including the zero frequency. -/
theorem sum_cos_eq (x y : Vertex (2 * n)) :
    ∑ k ∈ frequencies 3 n, Real.cos (2 * π * ⟪mode n k, embed (coord x - coord y)⟫) =
      if x = y then (2 * (n : ℝ)) ^ 3 else 0 := by
  split
  · next hxy =>
      subst y
      have hcard : #(Ico (-(n : ℤ)) n) = 2 * n := by rw [Int.card_Ico]; omega
      have h0 : embed (0 : Fin 3 → ℤ) = 0 := by ext; simp [embed]
      simp [h0, frequencies, Fintype.card_piFinset, hcard]
  · next hxy =>
      simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
        congrArg Complex.re (sum_exp_zero hxy)

end StatMech.RandomCurrent.Torus
