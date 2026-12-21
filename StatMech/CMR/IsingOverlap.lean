module

public import StatMech.CMR.PinShift

/-! Sequential forcing in the finite ferromagnetic Ising model, including
signed fields. Only the common pins are charged in the pair bound. -/

public section
noncomputable section
open Finset
namespace StatMech.CMR.SequentialForcing
open Reveal Real

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (K : E → ℝ) (h : V → ℝ)
  (hK : ∀ e, 0 ≤ K e) {l : List V} (hl : l.Nodup) (A D : Finset V)
  (hall : ∀ i ∈ A ∩ D, i ∈ l)

include hK hl hall

/-- The sharper cap requires a uniform lower bound on the mean at a future pin.
A linear supersolution suffices at all the other future sites. -/
theorem ising_overlap_of_cap (B C : V → ℝ)
    (hm : PinMeanLower G K h (A ∩ D) C l)
    (hb : PinSupersolutionWith G K (A ∩ D) B C l) :
    let μ := ising G K h
    μ.expect (fun X ↦ density μ l A X * density μ l D X) ≤
      (event μ (fun X ↦ A ∩ D ⊆ X))⁻¹ * exp (∑ i ∈ l.toFinset \ (A ∩ D), B i ^ 2) :=
  expect_mul_le_exp_of_pinRatioBound (ising_mass_pos G K h) (ising_holley G K h hK)
    hl A D hall (ising_pinRatioBound_of_supersolutionWith G K h hK _ B C hl hm hb)

theorem ising_overlap_of_supersolution (B : V → ℝ)
    (hb : PinSupersolution G K (A ∩ D) B l) :
    let μ := ising G K h
    μ.expect (fun X ↦ density μ l A X * density μ l D X) ≤
      (event μ (fun X ↦ A ∩ D ⊆ X))⁻¹ * exp (∑ i ∈ l.toFinset \ (A ∩ D), B i ^ 2) :=
  expect_mul_le_exp_of_pinRatioBound (ising_mass_pos G K h) (ising_holley G K h hK)
    hl A D hall (ising_pinRatioBound_of_supersolution G K h hK _ B hl hb)

/-- A coarse bound with no contraction or external field restrictions. -/
theorem ising_overlap_incident :
    let μ := ising G K h
    μ.expect (fun X ↦ density μ l A X * density μ l D X) ≤
      (event μ (fun X ↦ A ∩ D ⊆ X))⁻¹ *
        exp (∑ i ∈ l.toFinset \ (A ∩ D), (2 * ∑ e ∈ influenceEdges G i, |K e|)^2) :=
  expect_mul_le_exp_of_pinRatioBound (ising_mass_pos G K h) (ising_holley G K h hK)
    hl A D hall (ising_pinRatioBound_incident G K h _ hl)

end StatMech.CMR.SequentialForcing
