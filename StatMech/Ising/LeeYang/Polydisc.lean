module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination

/-!
# The multi-affine Lee–Yang theorem

A multi-affine polynomial is given by its coefficients, a function on finite sets of variables.
Being free of zeros in the open unit polydisc is preserved when the coefficients are multiplied by
the weight of one pair of variables. This follows from an elementary inequality for four complex
numbers. The theorem is an induction over the pairs, starting from `∏ x, (1 + z x)`.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace StatMech.LeeYang

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Polydisc

/-- If `p + q v` does not vanish for `|v| ≤ 1`, then `|q| < |p|`. -/
theorem normSq_lt_of_forall_ne {p q : ℂ} (h : ∀ v : ℂ, ‖v‖ ≤ 1 → p + q * v ≠ 0) :
    Complex.normSq q < Complex.normSq p := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  refine pow_lt_pow_left₀ ?_ (norm_nonneg _) two_ne_zero
  by_contra! hle
  by_cases hq : q = 0
  · subst hq
    refine h 0 (by simp) ?_
    simpa using hle
  · refine h (-p / q) ?_ (by field_simp; ring)
    rw [norm_div, norm_neg]
    exact div_le_one_of_le₀ hle (norm_nonneg _)

/-- A polynomial `p + q u + r v + s u v` without zeros in the closed bidisc stays nonzero at
`u = v = 1` if `q` and `r` are multiplied by conjugate numbers of absolute value at most one. -/
theorem pair_ne_zero {p q r s a : ℂ} (ha : ‖a‖ ≤ 1)
    (h : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → p + q * u + r * v + s * (u * v) ≠ 0) :
    p + a * q + conj a * r + s ≠ 0 := by
  have h1 (u : ℂ) (hu : ‖u‖ ≤ 1) :
      Complex.normSq (r + s * u) < Complex.normSq (p + q * u) :=
    normSq_lt_of_forall_ne fun v hv h0 ↦ h u v hu hv (by linear_combination h0)
  have h2 (v : ℂ) (hv : ‖v‖ ≤ 1) :
      Complex.normSq (q + s * v) < Complex.normSq (p + r * v) :=
    normSq_lt_of_forall_ne fun u hu h0 ↦ h u v hu hv (by linear_combination h0)
  have h3 := h2 1 (by simp)
  have h4 := h2 (-1) (by simp)
  obtain ⟨u, t, ht0, ht1, hu, rfl⟩ : ∃ (u : ℂ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ ‖u‖ = 1 ∧ a = t * u :=
    ⟨Complex.exp (a.arg * Complex.I), ‖a‖, norm_nonneg _, ha, Complex.norm_exp_ofReal_mul_I _,
      (Complex.norm_mul_exp_arg_mul_I a).symm⟩
  have h5 := h1 u hu.le
  have h6 := h1 (-u) (by simp [hu])
  have hu' : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, hu]
  suffices H : Complex.normSq (conj (t * u) * r + s) < Complex.normSq (p + t * u * q) by
    intro h0
    refine H.ne ?_
    rw [show conj (t * u) * r + s = -(p + t * u * q) by linear_combination h0,
      Complex.normSq_neg]
  have e1 : (r * conj (s * u)).re = (conj u * r * conj s).re := by
    congr 1
    simp only [map_mul]
    ring
  have e2 : (p * conj (q * u)).re = (p * conj (u * q)).re := by rw [mul_comm q]
  have e3 : (conj (t * u) * r * conj s).re = t * (conj u * r * conj s).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have e4 : (p * conj (t * u * q)).re = t * (p * conj (u * q)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal]
    ring
  simp only [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal,
    Complex.normSq_neg, mul_neg, map_neg, Complex.neg_re, hu', e1, e2, e3, e4,
    mul_one] at h3 h4 h5 h6 ⊢
  have hS : 0 < Complex.normSq p - Complex.normSq s -
      t * (Complex.normSq q - Complex.normSq r) := by
    nlinarith [mul_pos (show 0 < 1 + t by linarith) (sub_pos.2 (add_lt_add h3 h4)),
      mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 (add_lt_add h5 h6).le)]
  rcases ht1.eq_or_lt with rfl | ht1
  · linarith
  · linarith [mul_pos (sub_pos.2 ht1) hS, mul_nonneg ht0 (sub_nonneg.2 h5.le)]

/-- The multi-affine polynomial with coefficients `c` has no zero in the open unit polydisc. -/
def Stable (c : Finset V → ℂ) : Prop :=
  ∀ z : V → ℂ, (∀ x, ‖z x‖ < 1) → ∑ X : Finset V, (∏ x ∈ X, z x) * c X ≠ 0

/-- The factor `A x y` if `x` lies in the set and `y` does not. -/
def cut (A : V → V → ℂ) (X : Finset V) (x y : V) : ℂ := if x ∈ X ∧ y ∉ X then A x y else 1

/-- Multiplying the coefficients by the weight of one pair preserves the absence of zeros. -/
theorem Stable.mul_cut {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) {c : Finset V → ℂ} (hc : Stable c) (x y : V) :
    Stable fun X ↦ c X * (cut A X x y * cut A X y x) := by
  intro z hz
  set t : Finset V → ℂ := fun X ↦ (∏ w ∈ X, z w) * c X with ht
  have key := pair_ne_zero (p := ∑ X, if x ∈ X then 0 else if y ∈ X then 0 else t X)
    (q := ∑ X, if x ∈ X then if y ∈ X then 0 else t X else 0)
    (r := ∑ X, if x ∈ X then 0 else if y ∈ X then t X else 0)
    (s := ∑ X, if x ∈ X then if y ∈ X then t X else 0 else 0) (h1 x y) ?_
  · convert key using 1
    simp only [mul_sum, ← sum_add_distrib]
    refine Fintype.sum_congr _ _ fun X ↦ ?_
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [cut, hx, hy, ht, hA x y] <;> ring
  · intro u v hu hv
    convert hc (fun w ↦ z w * ((if w = x then u else 1) * if w = y then v else 1)) ?_ using 1
    · simp only [sum_mul, ← sum_add_distrib, prod_mul_distrib, prod_ite_eq']
      refine Fintype.sum_congr _ _ fun X ↦ ?_
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy, ht] <;> ring
    · intro w
      rw [norm_mul, norm_mul]
      have e1 : ‖if w = x then u else 1‖ ≤ 1 := by split_ifs <;> simp [hu]
      have e2 : ‖if w = y then v else 1‖ ≤ 1 := by split_ifs <;> simp [hv]
      calc _ ≤ ‖z w‖ * (1 * 1) := by gcongr
        _ < 1 := by simpa using hz w

theorem Stable.prod_cut {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) {c : Finset V → ℂ} (hc : Stable c) (x : V) (s : Finset V) :
    Stable fun X ↦ c X * ∏ y ∈ s, (cut A X x y * cut A X y x) := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert y s hy ih =>
    simpa only [prod_insert hy, mul_assoc, mul_comm, mul_left_comm] using ih.mul_cut hA h1 x y

theorem stable_prod_prod_cut {A : V → V → ℂ} (hA : ∀ x y, A y x = conj (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) (s : Finset V) :
    Stable fun X ↦ ∏ x ∈ s, ∏ y ∈ s, cut A X x y := by
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    simp only [prod_empty, mul_one]
    rw [← powerset_univ, ← prod_one_add, prod_ne_zero_iff]
    intro x _ h0
    have := hz x
    rw [show z x = -1 by linear_combination h0] at this
    simp at this
  | @insert x s hx ih =>
    convert ih.prod_cut hA h1 x s using 2 with X
    have : cut A X x x = 1 := by simp [cut]
    simp only [prod_insert hx, prod_mul_distrib, this, one_mul]
    ring

theorem prod_prod_cut (A : V → V → ℂ) (X : Finset V) :
    ∏ x, ∏ y, cut A X x y = ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y := by
  rw [← prod_subset (subset_univ X) fun x _ hx ↦ by simp [cut, hx]]
  refine prod_congr rfl fun x hx ↦ ?_
  rw [← prod_subset (subset_univ Xᶜ) fun y _ hy ↦ by simp_all [cut]]
  exact prod_congr rfl fun y hy ↦ by simp_all [cut]

end Polydisc

/-- **Lee–Yang theorem, multi-affine form.** Let `A` be a Hermitian matrix with entries of absolute
value at most one. The polynomial with the coefficient `∏ x ∈ X, ∏ y ∉ X, A x y` at the monomial
`∏ x ∈ X, z x` has no zero with `|z x| < 1` for all `x`. -/
theorem sum_prod_ne_zero {A : V → V → ℂ} (hA : ∀ x y, A y x = starRingEnd ℂ (A x y))
    (h1 : ∀ x y, ‖A x y‖ ≤ 1) {z : V → ℂ} (hz : ∀ x, ‖z x‖ < 1) :
    ∑ X : Finset V, (∏ x ∈ X, z x) * ∏ x ∈ X, ∏ y ∈ Xᶜ, A x y ≠ 0 := by
  simpa only [Polydisc.prod_prod_cut] using Polydisc.stable_prod_prod_cut hA h1 univ z hz

end StatMech.LeeYang
