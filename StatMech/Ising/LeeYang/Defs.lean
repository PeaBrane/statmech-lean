module

public import StatMech.RandomCurrent.Spin
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Partition sums of the Ising model with complex fields

The definitions for the Lee–Yang theorem on a finite network.
-/

@[expose] public section
noncomputable section
open Finset
open StatMech.RandomCurrent (Bit spin spinWeight)
namespace StatMech.LeeYang

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The Ising partition sum with couplings `J` on the edges and complex fields `h` at the sites. -/
def partition (G : Network V E) (J : E → ℝ) (h : V → ℂ) : ℂ :=
  ∑ σ : V → Bit, (spinWeight G J σ : ℂ) * Complex.exp (∑ v, h v * spin (σ v))

/-- The mean of the total spin in the uniform real field `h`. -/
def totalSpin (G : Network V E) (J : E → ℝ) (h : ℝ) : ℝ :=
  (∑ σ : V → Bit, spinWeight G J σ * Real.exp (h * ∑ v, spin (σ v)) * ∑ v, spin (σ v)) /
    ∑ σ : V → Bit, spinWeight G J σ * Real.exp (h * ∑ v, spin (σ v))

end StatMech.LeeYang
