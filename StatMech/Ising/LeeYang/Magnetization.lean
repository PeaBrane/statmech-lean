module

public import StatMech.Ising.LeeYang.Partition
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The magnetization in terms of the Lee–Yang zeros

The partition sum in a uniform field is a polynomial of degree `|V|` in `exp (-2 h)`. The mean total
spin is a sum over its zeros, by the logarithmic derivative. For ferromagnetic couplings the zeros
lie on the unit circle, and the real part of each summand is a rational function of `tanh h`.
-/

@[expose] public section
noncomputable section
open Finset
open StatMech.RandomCurrent (Bit spin spinWeight)
namespace StatMech.LeeYang

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Magnetization

omit [DecidableEq V] in
/-- A multiset with `|V|` elements can be indexed by `V`. -/
theorem exists_map_univ_eq {α : Type*} (m : Multiset α) (hm : m.card = Fintype.card V) :
    ∃ f : V → α, univ.val.map f = m := by
  induction m using Quotient.inductionOn with
  | h l =>
    let e : V ≃ Fin l.length := Fintype.equivFinOfCardEq (by simpa using hm.symm)
    refine ⟨l.get ∘ e, ?_⟩
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]
    rfl

omit [DecidableEq V] in
open Polynomial in
/-- A polynomial with the coefficients `c`, one summand for each set, has `|V|` zeros `ζ v`, and
the mean of `|V| - 2 |X|` is `∑ v, (ζ v + z) / (ζ v - z)`. -/
theorem exists_zeros (c : Finset V → ℂ) (hc : c univ ≠ 0) :
    ∃ ζ : V → ℂ, (∀ v, ∑ X : Finset V, ζ v ^ #X * c X = 0) ∧
      ∀ z : ℂ, ∑ X : Finset V, z ^ #X * c X ≠ 0 →
        (∑ X : Finset V, z ^ #X * c X * (Fintype.card V - 2 * #X)) / ∑ X : Finset V, z ^ #X * c X =
          ∑ v, (ζ v + z) / (ζ v - z) := by
  set P : ℂ[X] := ∑ Y : Finset V, C (c Y) * X ^ #Y with hP
  have heval (z : ℂ) : P.eval z = ∑ Y : Finset V, z ^ #Y * c Y := by
    rw [hP, eval_finsetSum]
    exact Fintype.sum_congr _ _ fun Y ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hcoeff : P.coeff (Fintype.card V) = c univ := by
    simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_single univ]
    · simp
    · intro Y _ hY
      exact ite_eq_right fun h ↦ hY ((card_eq_iff_eq_univ Y).1 h.symm)
    · simp
  have hdeg : P.natDegree = Fintype.card V := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcoeff ▸ hc)
    exact natDegree_sum_le_of_forall_le _ _ fun Y _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (card_le_univ Y)
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact hc hcoeff.symm
  have hs : P.Splits := IsAlgClosed.splits P
  obtain ⟨ζ, hζ⟩ := exists_map_univ_eq (V := V) P.roots (hs.natDegree_eq_card_roots ▸ hdeg)
  have hroot (v : V) : P.eval (ζ v) = 0 := by
    refine (mem_roots hP0).1 (hζ ▸ Multiset.mem_map_of_mem ζ (mem_univ v))
  refine ⟨ζ, fun v ↦ heval (ζ v) ▸ hroot v, fun z hz ↦ ?_⟩
  rw [← heval] at hz
  have hd : z * P.derivative.eval z = ∑ Y : Finset V, z ^ #Y * c Y * #Y := by
    rw [hP, derivative_sum, eval_finsetSum, mul_sum]
    refine Fintype.sum_congr _ _ fun Y ↦ ?_
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    rcases Nat.eq_zero_or_pos #Y with h | h
    · simp [h]
    · rw [← mul_pow_sub_one h.ne' z]
      ring
  have hn : ∑ Y : Finset V, z ^ #Y * c Y * (Fintype.card V - 2 * #Y) =
      Fintype.card V * P.eval z - 2 * (z * P.derivative.eval z) := by
    rw [hd, heval, mul_sum, mul_sum, ← sum_sub_distrib]
    exact Fintype.sum_congr _ _ fun Y ↦ by ring
  have hl := hs.eval_derivative_div_eval_of_ne_zero hz
  rw [← hζ, Multiset.map_map] at hl
  change _ = ∑ v, 1 / (z - ζ v) at hl
  rw [hn, ← heval, sub_div, mul_div_cancel_right₀ _ hz, mul_div_assoc, mul_div_assoc, hl, mul_sum,
    mul_sum, ← nsmul_one (Fintype.card V), ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine Fintype.sum_congr _ _ fun v ↦ ?_
  have h1 : z - ζ v ≠ 0 := fun h ↦ hz (sub_eq_zero.1 h ▸ hroot v)
  have h2 : ζ v - z ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  field_simp
  ring

/-- One summand for a zero `ζ ≠ 1` on the unit circle, as a function of `tanh h`. -/
theorem re_summand {ζ : ℂ} (h1 : ‖ζ‖ = 1) (h2 : 0 < (1 - ζ.re) / 2) (h : ℝ) :
    ((ζ + (Real.exp (-2 * h) : ℝ)) / (ζ - (Real.exp (-2 * h) : ℝ))).re =
      Real.tanh h / ((1 - ζ.re) / 2 + Real.tanh h ^ 2 * (1 - (1 - ζ.re) / 2)) := by
  set t := Real.exp (-2 * h) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hT : Real.tanh h = (1 - t) / (1 + t) := by
    have e : t = Real.exp (-h) * Real.exp (-h) := by rw [ht, ← Real.exp_add]; ring_nf
    have e' : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity), e]
    linear_combination 2 * Real.exp (-h) * e'
  have hn : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
  have hD : 0 < (1 - t) ^ 2 + 2 * t * (1 - ζ.re) := by
    nlinarith [mul_pos ht0 h2, sq_nonneg (1 - t)]
  have hN : Complex.normSq (ζ - t) = (1 - t) ^ 2 + 2 * t * (1 - ζ.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination hn
  have hR : (1 - ζ.re) / 2 + ((1 - t) / (1 + t)) ^ 2 * (1 - (1 - ζ.re) / 2) =
      ((1 - t) ^ 2 + 2 * t * (1 - ζ.re)) / (1 + t) ^ 2 := by
    field_simp
    ring
  rw [Complex.div_re, hN, hT, hR, ← add_div]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  rw [div_div_div_eq, div_eq_div_iff hD.ne' (by positivity)]
  linear_combination (1 + t) * ((1 - t) ^ 2 + 2 * t * (1 - ζ.re)) * hn

open Partition

/-- The mean total spin as a ratio of polynomials in `exp (-2 h)`. -/
theorem totalSpin_eq (G : Network V E) (J : E → ℝ) (h : ℝ) :
    totalSpin G J h =
      (∑ X : Finset V, Real.exp (-2 * h) ^ #X * weight G J X * (Fintype.card V - 2 * #X)) /
        ∑ X : Finset V, Real.exp (-2 * h) ^ #X * weight G J X := by
  have hs (X : Finset V) : ∑ v, spin (config X v) = Fintype.card V - 2 * #X := by
    have (v : V) : spin (config X v) = 1 - 2 * if v ∈ X then 1 else 0 := by
      rw [spin_config]
      split_ifs <;> norm_num
    rw [Fintype.sum_congr _ _ this, sum_sub_distrib, ← mul_sum]
    simp
  have hw (X : Finset V) : spinWeight G J (config X) * Real.exp (h * ∑ v, spin (config X v)) =
      Real.exp (∑ e, J e) * Real.exp (h * Fintype.card V) *
        (Real.exp (-2 * h) ^ #X * weight G J X) := by
    rw [spinWeight_config, hs, ← Real.exp_nat_mul,
      show h * (Fintype.card V - 2 * #X) = h * Fintype.card V + #X * (-2 * h) by ring,
      Real.exp_add]
    ring
  rw [totalSpin, ← configEquiv.sum_comp, ← configEquiv.sum_comp]
  change (∑ X, spinWeight G J (config X) * Real.exp (h * ∑ v, spin (config X v)) *
    ∑ v, spin (config X v)) / ∑ X, spinWeight G J (config X) *
      Real.exp (h * ∑ v, spin (config X v)) = _
  simp only [hw]
  simp only [hs, mul_assoc, ← mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero _), mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end Magnetization

open Partition Magnetization

variable (G : Network V E) {J : E → ℝ}

/-- **The magnetization in terms of the zeros.** For ferromagnetic couplings there are numbers
`s v ∈ (0, 1]`, one for each site and independent of the field, such that the mean total spin in the
field `h` is `∑ v, T / (s v + T ^ 2 (1 - s v))` with `T = tanh h`. If `exp (i θ)` runs over the
zeros of the partition sum in the variable `exp (-2 h)`, then `s v = sin² (θ / 2)`. -/
theorem exists_totalSpin_eq (hJ : ∀ e, 0 ≤ J e) : ∃ s : V → ℝ, (∀ v, s v ∈ Set.Ioc 0 1) ∧
    ∀ h : ℝ, totalSpin G J h =
      ∑ v, Real.tanh h / (s v + Real.tanh h ^ 2 * (1 - s v)) := by
  obtain ⟨ζ, h0, hζ⟩ := exists_zeros (fun X : Finset V ↦ (weight G J X : ℂ)) (by simp [weight])
  have hpos (t : ℝ) (ht : 0 < t) : 0 < ∑ X : Finset V, t ^ #X * weight G J X :=
    sum_pos (fun X _ ↦ mul_pos (pow_pos ht _) (weight_pos G J X)) univ_nonempty
  have h1 (v : V) : ‖ζ v‖ = 1 := by
    refine norm_eq_one_of_sum_eq_zero (bond_hermitian G J) (norm_bond_le_one G hJ) ?_
    simpa [weight] using h0 v
  have h2 (v : V) : (ζ v).re ≠ 1 := by
    intro hr
    have hi : ζ v = 1 := by
      have := Complex.normSq_apply (ζ v)
      rw [Complex.normSq_eq_norm_sq, h1, hr] at this
      exact Complex.ext hr (mul_self_eq_zero.1 (by linarith))
    have := h0 v
    rw [hi] at this
    exact (hpos 1 one_pos).ne' (by exact_mod_cast this)
  have h3 (v : V) : |(ζ v).re| ≤ 1 := h1 v ▸ Complex.abs_re_le_norm _
  have h4 (v : V) : 0 < (1 - (ζ v).re) / 2 :=
    half_pos (sub_pos.2 ((abs_le.1 (h3 v)).2.lt_of_ne (h2 v)))
  refine ⟨fun v ↦ (1 - (ζ v).re) / 2, fun v ↦ ⟨h4 v, by linarith [(abs_le.1 (h3 v)).1]⟩,
    fun h ↦ ?_⟩
  have hz := hpos _ (Real.exp_pos (-2 * h))
  have key := hζ (Real.exp (-2 * h) : ℝ) (by exact_mod_cast hz.ne')
  have hre := congrArg Complex.re key
  rw [Complex.re_sum] at hre
  simp only [re_summand (h1 _) (h4 _)] at hre
  rw [← hre, totalSpin_eq, ← Complex.ofReal_re (_ / _)]
  push_cast
  rfl

end StatMech.LeeYang
