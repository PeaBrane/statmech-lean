module

public import StatMech.SpinGlass.Overlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite block observables and metric hypotheses

Notation for Pei, *Power-law spin-glass order on positive-density sets without
moment assumptions*. Scales are logarithmic: the nominal population is exp t
and the inverse temperature is exp y. A law is a normalized annealed pair
distribution. The deterministic comparison works without a Gibbs assumption.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Blocks (V : Type*) := Finset (Finset V)
abbrev Pair (V : Type*) := (V → Bool) × (V → Bool)
abbrev Law (V : Type*) [Fintype V] [DecidableEq V] := Weight (Pair V)

def mass (A : Finset V) : ℝ := A.card
def pop (V : Type*) [Fintype V] : ℝ := Fintype.card V

def overlap (A : Finset V) (s : Pair V) : ℝ :=
  (∑ i ∈ A, Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) / mass A

def neg (μ : Law V) (A B : Finset V) : ℝ :=
  μ.expect fun s ↦ max 0 (-(overlap A s * overlap B s))

def gap (μ : Law V) (A : Finset V) : ℝ :=
  1 - μ.expect (fun s ↦ |overlap A s|)

def deficit (μ : Law V) (P : Blocks V) : ℝ :=
  ∑ A ∈ P, mass A * gap μ A

def below (C : Blocks V) (I : Finset V) : Blocks V := C.filter (· ⊆ I)

structure Partition (P : Blocks V) : Prop where
  inhabited : ∀ A ∈ P, A.Nonempty
  separate : Set.PairwiseDisjoint (↑P : Set (Finset V)) id
  full : P.biUnion id = univ

structure Refines (C P : Blocks V) : Prop where
  fine : Partition C
  coarse : Partition P
  covers : ∀ I ∈ P, (below C I).biUnion id = I
  exhaust : P.biUnion (below C) = C
  separate : Set.PairwiseDisjoint (↑P : Set (Finset V)) (below C)

def load (μ : Law V) (C P : Blocks V) : ℝ :=
  ∑ I ∈ P, (∑ A ∈ below C I, ∑ B ∈ below C I, mass A * mass B * neg μ A B) / mass I

def slack (g : ℝ) : ℝ := (1 - g) / 32
def child (g y t : ℝ) : ℝ := (g + slack g) * t - y
def rate (t : ℝ) : ℝ := (√(√t))⁻¹

variable [MetricSpace V]

def Narrow (A : Finset V) (r : ℝ) : Prop := ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ r
def Far (A B : Finset V) (r : ℝ) : Prop := ∀ i ∈ A, ∀ j ∈ B, r ≤ dist i j

def ball (i : V) (r : ℝ) : Finset V := by
  classical
  exact univ.filter (fun j ↦ dist i j ≤ r)

structure Geometry (V : Type*) [Fintype V] [DecidableEq V] [MetricSpace V]
    (d H : ℝ) : Prop where
  diam : Narrow (univ : Finset V) (H * exp (log (pop V) / d))
  volume : ∀ i : V, ∀ r : ℝ, 1 ≤ r → mass (ball i r) ≤ H * r ^ d
  cover : ∀ t : ℝ, 0 ≤ t → t ≤ log (pop V) →
    ∃ S : Finset V, mass S ≤ H * pop V / exp t ∧
      ∀ i : V, ∃ j ∈ S, dist i j ≤ exp (t / d)

structure Frame (P : Blocks V) (d H t : ℝ) : Prop extends Partition P where
  count : (P.card : ℝ) ≤ H * pop V / exp t
  width : ∀ A ∈ P, Narrow A ((H + 4) * exp (t / d))

/-- Single-block and separated-block inputs. The latter is used only on
the distance interval arising at a split. The constant b is the logarithm
of the (positive) lower strength prefactor. -/
structure Estimates (μ : Law V) (d H g y b K : ℝ) : Prop where
  terminal : ∀ t : ℝ, 0 ≤ t → ∀ A : Finset V, A.Nonempty →
    Narrow A ((H + 4) * exp (t / d)) →
    mass A * gap μ A ≤ K * (1 + exp (g*t-y)) * √(mass A)
  crossing : ∀ t : ℝ, 0 ≤ t → ∀ A B : Finset V, A.Nonempty → B.Nonempty →
    Narrow (A ∪ B) ((H + 4) * exp (t / d)) →
    Far A B (exp ((1 - slack g)*t / d)) →
    ∀ z : ℝ, z = b + y - g*t + (log (mass A) + log (mass B))/2 → 1 ≤ z →
    neg μ A B ≤ K * ((√z)⁻¹ + (√(mass A))⁻¹ + (√(mass B))⁻¹ +
      mass A * mass B * exp (3*y - 3*g*(1 - slack g)*t))

end StatMech.SpinGlass.PowerLaw.Metric
