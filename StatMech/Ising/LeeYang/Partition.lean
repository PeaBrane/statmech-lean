module

public import StatMech.Ising.LeeYang.Circle
public import StatMech.Ising.LeeYang.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Zeros of the Ising partition sum

In terms of the set of minus spins the partition sum is a positive factor times the multi-affine
polynomial of a real symmetric matrix, evaluated at `exp (-2 h v)`. For ferromagnetic couplings the
entries of the matrix lie in `(0, 1]`.
-/

@[expose] public section
noncomputable section
open Finset
open StatMech.RandomCurrent (Bit spin spinWeight)
namespace StatMech.LeeYang

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Partition

/-- The spin configuration with the set `X` of minus spins. -/
def config (X : Finset V) (v : V) : Bit := if v ∈ X then 1 else 0

omit [Fintype V] in
theorem spin_config (X : Finset V) (v : V) : spin (config X v) = if v ∈ X then -1 else 1 := by
  unfold config
  split_ifs <;> simp

/-- Spin configurations correspond to sets of minus spins. -/
def configEquiv : Finset V ≃ (V → Bit) where
  toFun := config
  invFun σ := {v | σ v = 1}
  left_inv X := by ext v; simp [config]
  right_inv σ := by
    funext v
    have : ∀ u : Bit, (if u = 1 then 1 else 0) = u := by decide
    simpa [config] using this (σ v)

variable (G : Network V E) (J : E → ℝ)

/-- The product of `exp (-2 J e)` over the edges `e` that join `x` and `y`. -/
def bond (x y : V) : ℝ :=
  ∏ e, (if G.src e = x ∧ G.dst e = y then Real.exp (-2 * J e) else 1) *
    if G.dst e = x ∧ G.src e = y then Real.exp (-2 * J e) else 1

omit [Fintype V] in
theorem bond_symm (x y : V) : bond G J y x = bond G J x y :=
  Fintype.prod_congr _ _ fun e ↦ by
    simp only [mul_comm, and_comm]

omit [Fintype V] in
theorem bond_pos (x y : V) : 0 < bond G J x y :=
  prod_pos fun _ _ ↦ mul_pos (by split_ifs <;> positivity) (by split_ifs <;> positivity)

omit [Fintype V] in
theorem bond_le_one {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y : V) : bond G J x y ≤ 1 := by
  have h (e : E) : Real.exp (-2 * J e) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hJ e])
  refine prod_le_one₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
  · exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · refine (mul_le_of_le_one_left ?_ ?_).trans ?_ <;> split_ifs <;>
      first | exact h e | exact le_rfl | positivity

/-- The Boltzmann weight of the configuration with minus spins `X`, up to a constant. -/
def weight (X : Finset V) : ℝ := ∏ x ∈ X, ∏ y ∈ Xᶜ, bond G J x y

theorem weight_pos (X : Finset V) : 0 < weight G J X :=
  prod_pos fun _ _ ↦ prod_pos fun _ _ ↦ bond_pos G J _ _

theorem prod_prod_ite (X : Finset V) (a b : V) (t : ℝ) :
    ∏ x ∈ X, ∏ y ∈ Xᶜ, (if a = x ∧ b = y then t else 1) = if a ∈ X ∧ b ∉ X then t else 1 := by
  simp only [ite_and, prod_ite_irrel, prod_const_one, prod_ite_eq, mem_compl]

theorem spinWeight_config (X : Finset V) :
    spinWeight G J (config X) = Real.exp (∑ e, J e) * weight G J X := by
  have h : weight G J X = ∏ e, (if G.src e ∈ X ∧ G.dst e ∉ X then Real.exp (-2 * J e) else 1) *
      if G.dst e ∈ X ∧ G.src e ∉ X then Real.exp (-2 * J e) else 1 := by
    simp only [weight, bond]
    rw [prod_congr rfl fun x _ ↦ prod_comm, prod_comm]
    refine Fintype.prod_congr _ _ fun e ↦ ?_
    simp only [prod_mul_distrib, prod_prod_ite]
  rw [h, spinWeight, Real.exp_sum, Real.exp_sum, ← prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun e ↦ ?_
  rw [spin_config, spin_config]
  by_cases h1 : G.src e ∈ X <;> by_cases h2 : G.dst e ∈ X <;>
    simp [h1, h2, ← Real.exp_add] <;> ring

/-- The partition sum is a nonzero factor times the multi-affine polynomial at `exp (-2 h v)`. -/
theorem partition_eq (h : V → ℂ) :
    partition G J h = Complex.exp (∑ e, (J e : ℂ)) * Complex.exp (∑ v, h v) *
      ∑ X : Finset V, (∏ x ∈ X, Complex.exp (-2 * h x)) *
        ∏ x ∈ X, ∏ y ∈ Xᶜ, (bond G J x y : ℂ) := by
  rw [partition, ← configEquiv.sum_comp, mul_sum]
  refine Fintype.sum_congr _ _ fun X ↦ ?_
  have e1 : ∑ v, h v * (spin (config X v) : ℂ) = ∑ v, h v + ∑ x ∈ X, -2 * h x := by
    rw [← univ_inter X, ← sum_ite_mem, ← sum_add_distrib]
    refine Fintype.sum_congr _ _ fun v ↦ ?_
    rw [spin_config, univ_inter]
    split_ifs <;> push_cast <;> ring
  change (spinWeight G J (config X) : ℂ) * Complex.exp (∑ v, h v * (spin (config X v) : ℂ)) = _
  rw [e1, spinWeight_config, Complex.exp_add, Complex.exp_sum X, weight]
  push_cast
  ring

omit [Fintype V] in
theorem bond_hermitian (x y : V) :
    (bond G J y x : ℂ) = starRingEnd ℂ (bond G J x y : ℂ) := by
  rw [Complex.conj_ofReal, bond_symm]

omit [Fintype V] in
theorem norm_bond_le_one {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    ‖(bond G J x y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (bond_pos G J x y).le]
  exact bond_le_one G hJ x y

theorem norm_exp_neg_two_mul (h : ℂ) : ‖Complex.exp (-2 * h)‖ = Real.exp (-2 * h.re) := by
  rw [Complex.norm_exp]
  simp

end Partition

open Partition

variable (G : Network V E) {J : E → ℝ}

/-- For ferromagnetic couplings the partition sum has no zero if all fields have positive real
part. -/
theorem partition_ne_zero (hJ : ∀ e, 0 ≤ J e) {h : V → ℂ} (hh : ∀ v, 0 < (h v).re) :
    partition G J h ≠ 0 := by
  rw [partition_eq]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (sum_prod_ne_zero (bond_hermitian G J) (norm_bond_le_one G hJ) fun v ↦ ?_)
  rw [norm_exp_neg_two_mul, Real.exp_lt_one_iff]
  linarith [hh v]

/-- For ferromagnetic couplings all zeros in a uniform complex field are purely imaginary. -/
theorem re_eq_zero_of_partition_eq_zero (hJ : ∀ e, 0 ≤ J e) {h : ℂ}
    (hh : partition G J (fun _ ↦ h) = 0) : h.re = 0 := by
  rw [partition_eq] at hh
  replace hh := (mul_eq_zero.1 hh).resolve_left
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  simp only [prod_const] at hh
  have := norm_eq_one_of_sum_eq_zero (bond_hermitian G J) (norm_bond_le_one G hJ) hh
  rw [norm_exp_neg_two_mul, Real.exp_eq_one_iff] at this
  linarith

end StatMech.LeeYang
