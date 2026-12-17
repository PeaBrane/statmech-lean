module

public import StatMech.CFT.Ramification

/-! Comparison of two spin hierarchies in an equal-charge channel.
The Ward operators here are data. They act on the entire lower correlation
on separated points, so no values assigned at coincident points enter. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState
variable {n : ℕ}

abbrev Separated (n : ℕ) := {z : Fin n → ℂ // Function.Injective z}

/-- Remove the second insertion and reverse the charge at the first. -/
def fused (s : Fin (n + 1) → Bool) (p : Fin (n + 1) × Fin (n + 1)) (i : Fin n) : Bool :=
  let j := p.2.succAbove i
  if j = p.1 then !(s p.1) else s j

def lower (F : Correlations) (s : Fin (n + 1) → Bool)
    (p : Fin (n + 1) × Fin (n + 1)) (z : Separated n) : ℂ :=
  F n (fused s p) z.val

/-- Level zero evaluates the lower function with one point removed. Every other
level is given by a common linear operator on the same lower function. -/
structure WardData (p : Fin (n + 1) × Fin (n + 1)) where
  op : (ℕ × ℕ) → (Fin (n + 1) → ℂ) → (Separated n → ℂ) →ₗ[ℂ] ℂ
  primary : ∀ z (h : Function.Injective (z ∘ p.2.succAbove)) f,
    op (0, 0) z f = f ⟨z ∘ p.2.succAbove, h⟩

/-- The common three-point coupling multiplies the primary and its descendants.
The two leading powers of the spin channel have already been stripped. -/
def level {p : Fin (n + 1) × Fin (n + 1)} (W : WardData p) (g : ℂ)
    (F : Correlations) (s : Fin (n + 1) → Bool) (z : Fin (n + 1) → ℂ) (k : ℕ × ℕ) : ℂ :=
  let δ := (z p.1 - z p.2) ^ 15
  W.op k z (g • lower F s p) * δ ^ k.1 * (star δ) ^ k.2

theorem level_zero {p : Fin (n + 1) × Fin (n + 1)} (W : WardData p) (g : ℂ)
    (F : Correlations) (s : Fin (n + 1) → Bool) (z : Fin (n + 1) → ℂ)
    (h : Function.Injective (z ∘ p.2.succAbove)) :
    level W g F s z (0, 0) = g * F n (fused s p) (z ∘ p.2.succAbove) := by
  unfold level
  rw [W.primary z h]
  simp [lower]

/-- Equality at order n kills every coefficient of the difference, including
all mixed levels, with no derivative estimates on the diagonal. -/
theorem levels_agree {F G : Correlations} (h : Agree F G n)
    {p : Fin (n + 1) × Fin (n + 1)} (W : WardData p) (g : ℂ)
    (s : Fin (n + 1) → Bool) (z : Fin (n + 1) → ℂ) (k : ℕ × ℕ) :
    level W g F s z k = level W g G s z k := by
  have he : lower F s p = lower G s p := funext fun x ↦ h _ _ x.property
  unfold level
  rw [he]

/-- Uniqueness for the convergent descendant expansion on the physical slice.
The parameter z records the spectators and uses z₁ − z₂ as a fifteenth root
of the physical separation of the chosen pair. -/
theorem spin_series_zero {F G : Correlations} (h : Agree F G n)
    {p : Fin (n + 1) × Fin (n + 1)} (W : WardData p) (g : ℂ)
    (s : Fin (n + 1) → Bool) (z : Fin (n + 1) → ℂ) {v : ℂ}
    (hs : HasSum (fun k ↦ level W g F s z k - level W g G s z k) v) : v = 0 := by
  simp_rw [levels_agree h W g s z, sub_self] at hs
  exact hs.unique hasSum_zero

end StatMech.ThreeState
