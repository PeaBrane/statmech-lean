module

public import StatMech.FK.Tiles.Occupation
public import StatMech.Potts.Association
public import StatMech.FK.DualWeight

/-!
# Screening by the cluster incident to the inner set

For the upper corner of the occupation table, keep every component
meeting the inner set. Screening means none of these components meets
the outer set. On a successful configuration the rest of the open
edges can be thinned without changing the retained components.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Occupation

variable {E V : Type} [Fintype E] [DecidableEq E]

/-- The configurations of a corner of the occupation table. -/
def cell (I O a b : Finset E) : Finset (Finset E) :=
  univ.filter fun A ↦ A ∩ I = a ∩ I ∧ A ∩ O = b ∩ O

/-- The facts needed to pass from a screened upper corner to the other corners. -/
structure Split (w : Finset E → ℝ) (I O : Finset E) (key : Finset E → Finset E)
    (good : Finset E → Prop) : Prop where
  inner : ∀ A ∈ cell I O univ univ, good A → I ⊆ key A
  sub : ∀ A ∈ cell I O univ univ, good A → key A ⊆ A
  outer : ∀ A ∈ cell I O univ univ, good A → Disjoint (key A) O
  stable : ∀ A ∈ cell I O univ univ, good A → ∀ X ⊆ A \ key A, key (key A ∪ X) = key A
  factor : ∀ A ∈ cell I O univ univ, good A → ∀ X ⊆ A \ key A,
    w (key A ∪ X) * w ∅ = w (key A) * w X

/-- Retain the open edges of all components incident to the open inner block. -/
def picked (G : Network V E) (I A : Finset E) : Finset E :=
  A.filter fun e ↦ ∃ i ∈ I, G.Linked A (G.src i) (G.src e)

/-- At the upper corner every tested edge is open, so one endpoint per edge suffices. -/
def screened (G : Network V E) (I O A : Finset E) : Prop :=
  ∀ i ∈ I, ∀ o ∈ O, ¬ G.Linked A (G.src i) (G.src o)

/-- A vertex set separating two families of open bonds. -/
def Cut (G : Network V E) (P X : Finset E) : Prop :=
  ∃ U : Set V, (∀ e ∈ P, G.src e ∈ U ∧ G.dst e ∈ U) ∧
    ∀ e ∈ X, G.src e ∉ U ∧ G.dst e ∉ U

end StatMech.Tiles.Occupation
