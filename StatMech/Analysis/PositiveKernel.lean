module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Positive complex kernels

We test arbitrary finite lists, allowing repetitions. The complex order includes
the assertion that the imaginary part of every quadratic form vanishes.
-/
@[expose] public section
open scoped ComplexOrder ComplexConjugate
namespace StatMech

def PositiveKernel {X : Type} (K : X → X → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → X) (c : ι → ℂ),
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * K (w i) (w j)

end StatMech
