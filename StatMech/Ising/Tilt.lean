module

public import StatMech.Ising.Binary
public import StatMech.Finite.Gibbs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A power tilt of the disorder law, followed by a Gibbs sample at the same temperature. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def bias (β : ℝ) (a : E → ℝ) (e : E) := tanh (β * a e)

def spins (β : ℝ) (a : E → ℝ) (J : E → Bool) : Weight (V → Bool) :=
  Weight.gibbs β (fun σ => ∑ e, a e * sign (satisfaction G J σ e))

/-- The common mass of fair disorders cancels in the outer normalization. -/
def tilted (β : ℝ) (a : E → ℝ) (n : ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  (∑ J : E → Bool, (spins G β a J).total ^ n *
    (spins G β a J).expect (fun σ => f (satisfaction G J σ))) /
  ∑ J : E → Bool, (spins G β a J).total ^ n

/-- Comparison for a single test. The last argument is the reference expectation.
Outside the stated ranges this predicate makes no assertion. -/
structure Comparison (n : ℝ) (strict : Prop) (x y : ℝ) : Prop where
  lower : n ∈ Set.Icc (0 : ℝ) 1 → x ≤ y
  upper : (n ∈ Set.Icc (1 : ℝ) 2 ∨ ∃ k : ℕ, n = (k : ℝ) + 1) → y ≤ x
  one : n = 1 → x = y
  strict_lower : n ∈ Set.Ico (0 : ℝ) 1 → (x < y ↔ strict)
  strict_upper : (n ∈ Set.Ioc (1 : ℝ) 2 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = (k : ℝ) + 1) → (y < x ↔ strict)

end StatMech.Tilt
