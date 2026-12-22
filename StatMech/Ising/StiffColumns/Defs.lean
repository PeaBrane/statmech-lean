module

public import StatMech.Ising.Binary
public import StatMech.Finite.Gibbs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Constructions.Pi

/-! An Ising spin glass on a strip with columns that are paths or cycles: the model, the law of the
couplings, and stiff columns. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Finset
namespace StatMech.StiffColumns

/-! ### The Ising model on a strip with columns that are paths or cycles -/

/-- The sites of the strip: `N` columns with `m` sites each. -/
abbrev Site (N m : ℕ) := Fin N × Fin m

/-- The site after `y` in a column, cyclically. -/
def next {m : ℕ} (y : Fin m) : Fin m := ⟨(y + 1) % m, Nat.mod_lt _ y.pos⟩

/-- The vertical bonds of a column, each named by its first site `y`. A closed column is a cycle
with `m` bonds, an open column is a path with `m - 1` bonds. -/
def bonds (closed : Bool) (m : ℕ) : Finset (Fin m) :=
  univ.filter fun y ↦ closed = true ∨ (y : ℕ) + 1 < m

/-- The score `∑ J^v σ σ + ∑ J^h σ σ`. `V x y` couples the sites `y` and `next y` of column `x`, and
`H x y` couples the sites `y` of the columns `x` and `x + 1`. -/
def score {N m : ℕ} (closed : Bool) (V H : Fin N → Fin m → ℝ) (σ : Site N m → Bool) : ℝ :=
  (∑ x, ∑ y ∈ bonds closed m, V x y * (Tilt.sign (σ (x, y)) * Tilt.sign (σ (x, next y)))) +
    ∑ x : Fin N, ∑ y, if h : (x : ℕ) + 1 < N then
      H x y * (Tilt.sign (σ (x, y)) * Tilt.sign (σ (⟨x + 1, h⟩, y))) else 0

/-- The Gibbs average `⟨σ_a σ_b⟩` at inverse temperature `β`. -/
def corr {N m : ℕ} (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m) : ℝ :=
  (Weight.gibbs β (score closed V H)).expect fun σ ↦ Tilt.sign (σ a) * Tilt.sign (σ b)

/-- The Gibbs average `⟨R²⟩` of the squared overlap `R = (N m)⁻¹ ∑ σ σ'` of two replicas. -/
def overlapSq {N m : ℕ} (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) : ℝ :=
  ((N * m : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, corr β closed V H a b ^ 2

/-! ### Disorder and stiff columns -/

/-- The law of the couplings: independent columns of vertical couplings with common law `μ`, and
independent horizontal couplings with laws `ν x y`, independent of the vertical ones. -/
def disorder {N m : ℕ} (μ : Measure (Fin m → ℝ)) (ν : Fin N → Fin m → Measure ℝ) :
    Measure ((Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)) :=
  (Measure.pi fun _ ↦ μ).prod (Measure.pi fun x ↦ Measure.pi (ν x))

/-- A column with couplings `v` is `(s, ρ)`-stiff if at most `ρ m` of its bonds have `|v y| < s`. -/
def Stiff {m : ℕ} (closed : Bool) (s ρ : ℝ) (v : Fin m → ℝ) : Prop :=
  (((bonds closed m).filter fun y ↦ |v y| < s).card : ℝ) ≤ ρ * m

/-- The probability that a column is stiff. -/
def stiffProb {m : ℕ} (closed : Bool) (s ρ : ℝ) (μ : Measure (Fin m → ℝ)) : ℝ :=
  μ.real {v | Stiff closed s ρ v}

/-- The fraction `ε_s = (6 A + 1/β)/s` of strong bonds that a column may violate. -/
def wallFraction (β A s : ℝ) : ℝ := (6 * A + 1 / β) / s

/-- The cost `ω(s, ρ) = 2 β A √(6 (H(ε_s) + ρ log 2))` per site, with `H` the binary entropy. -/
def wallCost (β A s ρ : ℝ) : ℝ :=
  2 * β * A * √(6 * (binEntropy (wallFraction β A s) + ρ * log 2))

/-- The law of a column `S ζ_y`: one scale `S` with law `τ` times independent `ζ_y` with law `κ`. -/
def scaledLaw (τ κ : Measure ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  (τ.prod (Measure.pi fun _ : Fin m ↦ κ)).map fun p y ↦ p.1 * p.2 y

end StatMech.StiffColumns
