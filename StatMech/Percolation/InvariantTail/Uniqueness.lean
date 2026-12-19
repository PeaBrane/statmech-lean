module

public import StatMech.Percolation.InvariantTail
public import StatMech.Percolation.InvariantTail.Graph
public import StatMech.CMR.Coalescence.Measurable

/-! Exterior versions of the uniqueness event for a stationary random graph. -/
@[expose] public section
noncomputable section
open MeasureTheory StatMech.CMR.BK Filter
namespace StatMech.InvariantTail

variable {V Ω : Type*} [AddGroup V] [Countable V]
  [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → SimpleGraph V}

theorem exists_measurableSet_atMostOne_ae (w : ℕ → MeasurableSpace Ω) (hw : Monotone w)
    (hle : ∀ i, w i ≤ m) (hG : ∀ x y, MeasurableSet[⨆ i, w i] {ω | (G ω).Adj x y})
    (ext : MeasurableSpace Ω) (shift : V → Ω → Ω)
    (hμ : ∀ t, @MeasurePreserving Ω Ω m m (shift t) μ μ)
    (htrans : ∀ t ω x y, (G (shift t ω)).Adj x y ↔ (G ω).Adj (x + t) (y + t))
    (hshift : ∀ i, ∃ t, @Measurable Ω Ω ext (w i) (shift t)) :
    ∃ U : Set Ω, MeasurableSet[ext] U ∧ ∀ᵐ ω ∂μ, ω ∈ U ↔ AtMostOne (G ω) := by
  let _ : MeasurableSpace Ω := m
  have hA : MeasurableSet[⨆ i, w i] {ω | AtMostOne (G ω)} :=
    @Measurable.setOf _ (⨆ i, w i) _ (@measurable_atMostOne _ _ (⨆ i, w i) G _ hG)
  have h := exists_measurableSet_ae_eq_of_le (μ := μ) w hw hle hA ext
  suffices hU : ∃ U : Set Ω, MeasurableSet[ext] U ∧ U =ᵐ[μ] {ω | AtMostOne (G ω)} by
    obtain ⟨U, hm, ha⟩ := hU
    exact ⟨U, hm, eventuallyEqSet_iff.mp ha⟩
  apply h
  intro i
  obtain ⟨t, ht⟩ := hshift i
  exact ⟨shift t, hμ t, eventuallyEqSet_iff.mpr (ae_of_all μ fun ω =>
    (atMostOne_iff (shiftIso t (htrans t ω))).symm), ht⟩

end StatMech.InvariantTail
