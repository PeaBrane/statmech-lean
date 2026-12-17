module

public import StatMech.Finite.Weight
public import Mathlib.Data.Fintype.BigOperators

/-! A Bernoulli marginal with true denoting an occupied bond. -/
@[expose] public section
noncomputable section
namespace StatMech.Weight

def bernoulli (p : Set.Icc (0 : ℝ) 1) : Weight Bool where
  mass b := if b then p.val else 1 - p.val
  nonneg b := by split; exact p.property.1; exact sub_nonneg.mpr p.property.2
  pos := by simp

theorem bernoulli_expect (p : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (bernoulli p).expect f = p.val * f true + (1 - p.val) * f false := by
  simp [expect, total, bernoulli, smul_eq_mul]

end StatMech.Weight
