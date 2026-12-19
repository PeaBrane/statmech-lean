module

public import StatMech.Potts.PartitionLimit
public import StatMech.CFT.MobiusForms

/-! # Möbius covariance from FK connection densities -/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState

/-- Common weight for all the singleton-free FK patterns, with exponent
`2/15` per insertion. This can apply to either kind of connectivity event. -/
def PartitionCovariant (P : PartitionDensities) : Prop :=
  ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    ∀ m : Mobius, (∀ i, m.denom (x i) ≠ 0) →
    P n B (m.apply ∘ x) = (∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * P n B x

variable {P : PartitionDensities}

theorem PartitionCovariant.exactDensities (h : PartitionCovariant P) :
    PartitionCovariant (exactDensities P) := by
  intro n B hB x hx m hm
  exact exactDensities_covariant P B hB x _ _ fun C hC ↦ h C hC x hx m hm

theorem PartitionCovariant.spin (h : PartitionCovariant P) :
    MobiusCovariant (partitionSpin P) := by
  intro n s x hx m hm
  exact partitionSpin_covariant P s x _ _ fun B hB ↦ h B hB x hx m hm

end StatMech.ThreeState
