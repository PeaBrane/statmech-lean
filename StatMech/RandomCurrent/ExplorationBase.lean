module

public import StatMech.RandomCurrent.Common
public import StatMech.Finite.Bernoulli
public import StatMech.Finite.Product

/-! Centered counts for the fixed-environment cluster exploration in §3. -/
@[expose] public section
noncomputable section
namespace StatMech.RandomCurrent.GGR

/-- Expected minus observed number of open edges for a fixed query set. -/
def delta {E : Type*} (p : ℝ) (s : Finset E) (b : E → Bool) : ℝ :=
  p * s.card - (bonds s b).card

end StatMech.RandomCurrent.GGR
