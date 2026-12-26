module

public import StatMech.FK.Tiles.ShellMoments

/-!
# Occupation tables for a collar

We use the four extreme boundary patterns suggested by Chang, Liu, Ma
and Xu's Ising work (UniqueCFT.Analysis.OddsExtreme, revision 556d506).
Here the variables are subsets of *open* bonds. Switching the reference
smoothing before ordering configurations would reverse some coordinates.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles.Occupation

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A table entry sums out all bonds in the collar. The arguments are
restricted to their supports, so every entry has a realization for disjoint supports. -/
def table (w : Finset E → ℝ) (I O a b : Finset E) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset E ↦ A ∩ I = a ∩ I ∧ A ∩ O = b ∩ O), w A

/-- A two-sided comparison of any two rows, tested at any two columns. -/
def Odds (P : Finset E → Finset E → ℝ) (C : ℝ) : Prop :=
  ∀ a b u v, P a b * P u v ≤ C * (P a v * P u b)

/-- Ordered two-by-two minors after summing over unspecified bonds. -/
def Ordered (P : Finset E → Finset E → ℝ) : Prop :=
  ∀ a u b v, a ⊆ u → b ⊆ v → P a v * P u b ≤ P a b * P u v

/-- A single comparison of the four fully closed or open patterns. -/
def Corners (P : Finset E → Finset E → ℝ) (C : ℝ) : Prop :=
  P ∅ ∅ * P univ univ ≤ C * (P ∅ univ * P univ ∅)

end StatMech.Tiles.Occupation
