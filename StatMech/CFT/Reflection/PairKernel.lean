module

public import StatMech.CFT.Reflection.Dilation

/-! # Dimensionless centered pairs and the disk cross ratio -/
@[expose] public section
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS

/-- Absorb the two spin factors so that disk maps act by substitution. -/
def unitPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : ℂ → ℂ → H) (x y : ℂ) : H :=
  (↑(‖x - y‖ ^ ((4 : ℝ) / 15)) : ℂ) • W x y

/-- Cross ratio of the reflected first pair and the second pair, also at zero. -/
def diskRatio (x y u v : ℂ) : ℂ :=
  (conj x - conj y) * (u - v) / ((1 - conj y * u) * (1 - conj x * v))

def Good (x y : ℂ) : Prop := ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ x ≠ y

end StatMech.ThreeState.OS
