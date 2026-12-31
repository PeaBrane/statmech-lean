module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

/-! Finite nonnegative weights, normalized only when taking expectations. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech

structure Weight (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  pos : 0 < ∑ x, mass x

namespace Weight

variable {Ω Γ F : Type*} [Fintype Ω] [Fintype Γ] [AddCommMonoid F] [Module ℝ F]

theorem ext {μ ν : Weight Ω} (h : μ.mass = ν.mass) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

def total (μ : Weight Ω) : ℝ := ∑ x, μ.mass x

theorem total_pos (μ : Weight Ω) : 0 < μ.total := μ.pos

def expect (μ : Weight Ω) (f : Ω → F) : F :=
  μ.total⁻¹ • ∑ x, μ.mass x • f x

@[simp] theorem expect_const (μ : Weight Ω) (a : F) :
    μ.expect (fun _ => a) = a := by
  unfold expect
  rw [← sum_smul, smul_smul, show (∑ x, μ.mass x) = μ.total from rfl,
    inv_mul_cancel₀ μ.total_pos.ne', one_smul]

theorem expect_add (μ : Weight Ω) (f g : Ω → F) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp only [expect, smul_add, sum_add_distrib]

theorem expect_finsetSum {ι : Type*} (μ : Weight Ω) (s : Finset ι) (f : ι → Ω → F) :
    μ.expect (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [expect, smul_sum]
  exact sum_comm

theorem expect_smul_comm {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    (μ : Weight Ω) (a : R) (f : Ω → F) :
    μ.expect (fun x ↦ a • f x) = a • μ.expect f := by
  unfold expect
  simp_rw [fun x ↦ smul_comm (μ.mass x) a (f x)]
  rw [← smul_sum, smul_comm μ.total⁻¹ a]

theorem expect_smul (μ : Weight Ω) (a : ℝ) (f : Ω → F) :
    μ.expect (fun x => a • f x) = a • μ.expect f := by
  exact μ.expect_smul_comm a f

theorem expect_mul {K : Type*} [Semiring K] [Module ℝ K] [SMulCommClass ℝ K K]
    (μ : Weight Ω) (a : K) (f : Ω → K) :
    μ.expect (fun x ↦ a * f x) = a * μ.expect f :=
  μ.expect_smul_comm a f

/-- Compare weighted descriptions of the same experiment using both marginals. -/
theorem marginal_transfer (μ : Weight Ω) (ν : Weight Γ) (joint : Ω → Γ → ℝ)
    (hμ : ∀ x, ∑ y, joint x y = μ.mass x)
    (hν : ∀ y, ∑ x, joint x y = ν.mass y)
    (f : Ω → F) (g : Γ → F)
    (hg : ∀ y, ∑ x, joint x y • f x = ν.mass y • g y) :
    μ.expect f = ν.expect g := by
  have ht : μ.total = ν.total := by
    unfold total
    simp_rw [← hμ, ← hν]
    rw [sum_comm]
  unfold expect
  rw [ht]
  simp_rw [← hμ, sum_smul, ← hg]
  rw [sum_comm]

end Weight
end StatMech
