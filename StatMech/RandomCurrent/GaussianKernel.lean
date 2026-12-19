module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the Gaussian kernel

A single-coordinate exponential is a power series in rank-one kernels with
nonnegative coefficients. Iterating this observation gives the Cauchy–Schwarz
bound for the interaction between the two halves of a reflected torus.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus

variable {A B I : Type*} [Fintype A] [Fintype B] {c : ℝ}

private theorem add_coordinate (hc : 0 ≤ c) (z : A → ℝ) (K : A → A → ℝ)
    (hK : ∀ f : A → ℝ, 0 ≤ ∑ a, ∑ b, f a * f b * K a b) (f : A → ℝ) :
    0 ≤ ∑ a, ∑ b, f a * f b * K a b * Real.exp (c * z a * z b) := by
  have term (a b : A) : HasSum (fun n : ℕ ↦
      (c ^ n / n.factorial) * ((f a * z a ^ n) * (f b * z b ^ n) * K a b))
      (f a * f b * K a b * Real.exp (c * z a * z b)) := by
    rw [Real.exp_eq_exp_ℝ]
    have hs := NormedSpace.expSeries_div_hasSum_exp (c * z a * z b)
    refine (hs.mul_left (f a * f b * K a b)).congr_fun fun n ↦ ?_
    simp only [mul_pow]
    ring
  apply HasSum.nonneg _ (hasSum_sum (s := univ) fun a _ ↦
    hasSum_sum (s := univ) fun b _ ↦ term a b)
  intro n
  simp only [← mul_sum]
  exact mul_nonneg (div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _))
    (hK fun a ↦ f a * z a ^ n)

private theorem exp_dot_nonneg (hc : 0 ≤ c) (x : A → I → ℝ) (s : Finset I) (f : A → ℝ) :
    0 ≤ ∑ a, ∑ b, f a * f b * Real.exp (c * ∑ i ∈ s, x a i * x b i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simpa only [sum_empty, mul_zero, Real.exp_zero, mul_one, sq, sum_mul_sum] using
      sq_nonneg (∑ a, f a)
  | @insert i s hi ih =>
    have h := add_coordinate hc (fun a ↦ x a i)
      (fun a b ↦ Real.exp (c * ∑ j ∈ s, x a j * x b j)) ih f
    refine h.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_)
    rw [mul_assoc, ← Real.exp_add, sum_insert hi, mul_add, add_comm, mul_assoc c]

variable [Fintype I]

/-- Gaussian positivity with arbitrary signed coefficients, including repeated points. -/
theorem gaussian_nonneg (hc : 0 ≤ c) (f : A → ℝ) (x : A → I → ℝ) :
    0 ≤ ∑ a, ∑ b, f a * f b * Real.exp (-c * ∑ i, (x a i - x b i) ^ 2) := by
  have h := exp_dot_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc) x univ
    (fun a ↦ f a * Real.exp (-c * ∑ i, x a i ^ 2))
  refine h.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_)
  rw [mul_mul_mul_comm (f a), mul_assoc (f a * f b), ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

private def pairing (c : ℝ) (f : A → ℝ) (g : B → ℝ) (x : A → I → ℝ) (y : B → I → ℝ) : ℝ :=
  ∑ a, ∑ b, f a * g b * Real.exp (-c * ∑ i, (x a i - y b i) ^ 2)

private theorem pairing_mul (c s t : ℝ) (f : A → ℝ) (g : B → ℝ)
    (x : A → I → ℝ) (y : B → I → ℝ) :
    pairing c (fun a ↦ s * f a) (fun b ↦ t * g b) x y = pairing c f g x y * (s * t) := by
  simp only [pairing, sum_mul]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

private theorem pairing_swap (c : ℝ) (f : A → ℝ) (g : B → ℝ)
    (x : A → I → ℝ) (y : B → I → ℝ) :
    pairing c g f y x = pairing c f g x y := by
  unfold pairing
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm (g b)]
  simp only [sub_sq_comm (y b _)]

/-- Gaussian Cauchy–Schwarz for two families of configurations, allowing signed weights. -/
theorem gaussian_cs (hc : 0 ≤ c) (f : A → ℝ) (g : B → ℝ)
    (x : A → I → ℝ) (y : B → I → ℝ) :
    (∑ a, ∑ b, f a * g b * Real.exp (-c * ∑ i, (x a i - y b i) ^ 2)) ^ 2 ≤
      (∑ a, ∑ a', f a * f a' * Real.exp (-c * ∑ i, (x a i - x a' i) ^ 2)) *
      (∑ b, ∑ b', g b * g b' * Real.exp (-c * ∑ i, (y b i - y b' i) ^ 2)) := by
  have hpoly (t : ℝ) :
      0 ≤ pairing c f f x x * (t * t) + 2 * pairing c f g x y * t + pairing c g g y y := by
    have h := gaussian_nonneg hc (Sum.elim (fun a ↦ t * f a) (fun b ↦ 1 * g b)) (Sum.elim x y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib] at h
    change 0 ≤ pairing c (fun a ↦ t * f a) (fun a ↦ t * f a) x x +
      pairing c (fun b ↦ 1 * g b) (fun a ↦ t * f a) y x +
      (pairing c (fun a ↦ t * f a) (fun b ↦ 1 * g b) x y +
      pairing c (fun b ↦ 1 * g b) (fun b ↦ 1 * g b) y y) at h
    rw [pairing_mul, pairing_mul, pairing_mul, pairing_mul, pairing_swap c f g] at h
    exact h.trans_eq (by ring)
  have h := discrim_le_zero hpoly
  rw [discrim] at h
  change pairing c f g x y ^ 2 ≤ pairing c f f x x * pairing c g g y y
  linarith only [h]

end StatMech.RandomCurrent.Torus
