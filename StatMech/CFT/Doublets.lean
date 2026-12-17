module

public import StatMech.CFT.Alternating
public import StatMech.CFT.Lens
public import StatMech.CFT.ConcreteBraid

/-! The three pairs of solutions in charge coordinates. -/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.FourSpin
open Channel Concrete

def chargedPair (z : ℂ) : Doublet := (chart parafermion z, chart spin z)
def regularPair (z : ℂ) : Doublet := (chart vacuum z, -chart energy z)
def alternatePair (z : ℂ) : Doublet := (altVacuum z, altEnergy z)

/-- In these coordinates the alternating channels reflect among themselves. -/
structure Connection where
  W : Doublet ≃ₗ[ℂ] Doublet
  J : Doublet →ₗ[ℂ] Doublet
  involutive : Function.Involutive J
  regular : ∀ z ∈ lens, chargedPair (1 - z) = W (regularPair z)
  alternate : ∀ z ∈ lens, alternatePair (1 - z) = J (alternatePair z)

end StatMech.ThreeState.FourSpin
