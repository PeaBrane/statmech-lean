module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Uniform particle displacements for the periodic negative-Riesz gas

Lean statement of Theorem 1 (`thm:finite`, "Uniform particle displacements") of Y. R. Pei,
*Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases*,
arXiv:2609.28503v1. Equation and lemma labels refer to the LaTeX source of that paper.

## Model

Fix `0 < a < 1`, an integer `N ≥ 2` and `β > 0`. Particles on the circle `ℝ / Nℤ` interact through
the periodic kernel whose local singular term is `-|r|^a`, with a uniform neutralizing background.
We use the image form of the kernel, eq. `(images)` of the manuscript,

  `g(r) = -|r|^a - ∑_{m ≥ 1} (|r + mN|^a + |r - mN|^a - 2 (mN)^a)`.

It differs from the Fourier form, eq. `(kernel)`, by an additive constant (`g_N(0)`), which does not
change any Gibbs measure below.

The particle-Palm law roots one particle at `0` and orders the others cyclically,
`0 = Y₀ < Y₁ < ⋯ < Y_{N-1} < N`. It has density proportional to `exp(-β H_N(Y))` on this chamber,
where `H_N(Y) = ∑_{0 ≤ i < j < N} g(Y_j - Y_i)`, eq. `(palm-energy)`. The free coordinates
`Y₁, …, Y_{N-1}` form a point of `EuclideanSpace ℝ (Fin (N - 1))` with Lebesgue measure.

The reduction from the labeled ensemble, eq. `(ensemble)`, to this density is not formalized here:
the theorem is stated for the Palm density itself, as in the manuscript.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory

/-- Image form of the periodic negative-Riesz kernel on a circle of length `L`. -/
def kernel (a L r : ℝ) : ℝ :=
  -|r| ^ a - ∑' m : ℕ,
    (|r + (m + 1 : ℝ) * L| ^ a + |r - (m + 1 : ℝ) * L| ^ a - 2 * ((m + 1 : ℝ) * L) ^ a)

/-- Free coordinates `Y₁, …, Y_{N-1}` of an anchored configuration. -/
abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin (N - 1))

/-- Anchored positions: `Y 0 = 0`, `Y i = y (i - 1)` for `1 ≤ i ≤ N - 1`, and `Y N = N`. -/
def pos (N : ℕ) (y : Config N) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N - 1 then y ⟨i - 1, by omega⟩ else if i = N then N else 0

/-- The anchored chamber `0 = Y₀ < Y₁ < ⋯ < Y_{N-1} < Y_N = N`. -/
def chamber (N : ℕ) : Set (Config N) :=
  {y | ∀ i < N, pos N y i < pos N y (i + 1)}

/-- Palm energy `H_N(Y) = ∑_{0 ≤ i < j < N} g(Y_j - Y_i)`. -/
def energy (a : ℝ) (N : ℕ) (y : Config N) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, kernel a N (pos N y j - pos N y i)

/-- Unnormalized Palm weight `exp(-β H_N(Y)) dY` on the chamber. -/
def palmWeight (a β : ℝ) (N : ℕ) : Measure (Config N) :=
  (volume.restrict (chamber N)).withDensity fun y ↦
    ENNReal.ofReal (Real.exp (-(β * energy a N y)))

/-- The particle-Palm law: the normalized Palm weight. -/
def palmLaw (a β : ℝ) (N : ℕ) : Measure (Config N) :=
  (palmWeight a β N Set.univ)⁻¹ • palmWeight a β N

-- Theorem 1 (`uniform_particle_displacements`) is proved in `StatMech.Riesz.Main`,
-- which imports the proof modules built on these definitions.

end

end Peapods.NegativeRiesz
