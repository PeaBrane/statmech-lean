module

public import StatMech.RandomCurrent.Box
public import StatMech.RandomCurrent.Correlation

/-! Periodic nearest-neighbor couplings and the shifted partition function. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N]

def nextV (i : Fin 3) (x : Vertex N) : Vertex N :=
  Function.update x i (x i + 1)

def prevV (i : Fin 3) (x : Vertex N) : Vertex N :=
  Function.update x i (x i - 1)

def net (N : ℕ) [NeZero N] : Network (Vertex N) (Edge N) where
  src := Prod.snd
  dst e := nextV e.1 e.2

def two (β : ℝ) (x y : Vertex N) : ℝ :=
  corr (net N) (coupling N β) (pair x y)

def edgeEnergy (u : Vertex N → ℝ) : ℝ :=
  ∑ e : Edge N, (u e.2 - u (nextV e.1 e.2)) ^ 2

def lap (u : Vertex N → ℝ) (x : Vertex N) : ℝ :=
  ∑ i : Fin 3, (2 * u x - u (nextV i x) - u (prevV i x))

def shifted (β : ℝ) (u : Vertex N → ℝ) : ℝ :=
  ∑ σ : Vertex N → Bit, Real.exp (-(β / 2) * edgeEnergy (fun x => spin (σ x) - u x))

def Gaussian (N : ℕ) [NeZero N] (β : ℝ) : Prop :=
  ∀ u : Vertex N → ℝ, shifted β u ≤ shifted β (0 : Vertex N → ℝ)

def form (β : ℝ) (f : Vertex N → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * f y * two β x y

def zeroMode (N : ℕ) [NeZero N] (β : ℝ) : ℝ :=
  (∑ x : Vertex N, ∑ y : Vertex N, two β x y) / ((N : ℝ) ^ 3) ^ 2

def coord (x : Vertex N) : Fin 3 → ℤ := fun i => (x i).val

end StatMech.RandomCurrent.Torus
