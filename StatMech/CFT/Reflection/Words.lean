module

public import StatMech.Analysis.PositiveKernel
public import StatMech.Potts.ArmNormalization

/-!
# Reflected words in the upper half-plane

Snap an upper point to the lattice first, then reflect its lattice site exactly.
Rounding the reflected point independently can place it one row away.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

structure UpperWord where
  n : ℕ
  s : Fin n → Bool
  x : Fin n → ℂ
  inj : Function.Injective x
  upper : ∀ i, 0 < (x i).im

def signs (X Y : UpperWord) : Fin (X.n + Y.n) → Bool :=
  Fin.append (fun i ↦ !(X.s (Fin.rev i))) Y.s

def points (X Y : UpperWord) : Fin (X.n + Y.n) → ℂ :=
  Fin.append (fun i ↦ conj (X.x (Fin.rev i))) Y.x

def gram (F : Correlations) (X Y : UpperWord) : ℂ :=
  F (X.n + Y.n) (signs X Y) (points X Y)

def mirror (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)

def latticeSites (k : ℕ) (X Y : UpperWord) : Fin (X.n + Y.n) → ℤ × ℤ :=
  Fin.append (fun i ↦ mirror (cell k (X.x (Fin.rev i)))) (cell k ∘ Y.x)

def boxGram (k r : ℕ) (X Y : UpperWord) : ℂ :=
  (SquareBox.normalized k r).moment (X.n + Y.n) (signs X Y)
    (squarePoint k ∘ latticeSites k X Y)

end StatMech.ThreeState.OS
