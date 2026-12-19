module

public import StatMech.CFT.PairMixing

/-! The reflected witness in the lower half of Proposition 2.1.
Reflection conjugates the charges. We put the positive spectator first. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open ReferenceGauge

def NeutralPair.reflected (r : ℝ) : Config := ![-2, 2, ↑(r / 2), -↑(r / 2)]

def NeutralPairLower (F : Correlations) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * r ^ ((4 : ℝ) / 5) ≤ (NeutralPair.centered F (NeutralPair.reflected r)).re

/-- Exchanging the inner pair gives the cross term in the reflected form. -/
def NeutralPair.cross (r : ℝ) : Config := ![-2, 2, -↑(r / 2), ↑(r / 2)]

def NeutralPairSumLower (F : Correlations) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * r ^ ((4 : ℝ) / 5) ≤ (NeutralPair.centered F (NeutralPair.reflected r)).re +
      (NeutralPair.centered F (NeutralPair.cross r)).re

end StatMech.ThreeState
