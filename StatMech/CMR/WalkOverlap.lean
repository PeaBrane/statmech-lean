module

public import StatMech.CMR.IsingOverlap
public import StatMech.CMR.PinCap
public import StatMech.CMR.WalkBound

/-! Explicit second moments at every finite walk cutoff. Unfinished walks
receive the full cap, so no infinite walk expansion is needed for the bound. -/

public section
noncomputable section
open Finset
namespace StatMech.CMR.SequentialForcing
open Reveal Real

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (K : E → ℝ) (h : V → ℝ) {l : List V}

theorem ising_overlap_walk (hK : ∀ e, 0 ≤ K e) {ρ : ℝ} (hrow : WalkRows G K ρ)
    (hρ : ρ < 1) (hl : l.Nodup) (A D : Finset V) (hall : ∀ i ∈ A ∩ D, i ∈ l)
    (n : ℕ) :
    let μ := ising G K h
    μ.expect (fun X ↦ density μ l A X * density μ l D X) ≤
      (event μ (fun X ↦ A ∩ D ⊆ X))⁻¹ *
        exp (∑ i ∈ l.toFinset \ (A ∩ D), (walkBound G K (A ∩ D) l 2 n i)^2) :=
  ising_overlap_of_supersolution G K h hK hl A D hall _
    (pinSupersolutionWith_walkBound G K hK (A ∩ D) l hl hrow hρ zero_le_two n)

/-- With at most six earlier incident bonds at each common pin the cap
improves from 2 to 1.31, uniformly in all earlier spin patterns. -/
theorem ising_overlap_walk_131 (hK : ∀ e, 0 ≤ K e ∧ K e ≤ 0.028)
    (hh : ∀ x, -0.0841 ≤ h x) (hdeg : ∀ x, (influenceEdges G x).card ≤ 12)
    (hl : l.Nodup) (A D : Finset V) (hall : ∀ i ∈ A ∩ D, i ∈ l)
    (ho : SixEarlier G (A ∩ D) l) (n : ℕ) :
    let μ := ising G K h
    μ.expect (fun X ↦ density μ l A X * density μ l D X) ≤
      (event μ (fun X ↦ A ∩ D ⊆ X))⁻¹ *
        exp (∑ i ∈ l.toFinset \ (A ∩ D), (walkBound G K (A ∩ D) l 1.31 n i)^2) := by
  have hk : ∀ e, 0 ≤ K e := fun e ↦ (hK e).1
  have rows : WalkRows G K 0.336 := futureEdges_row_le G K hK hdeg ∅
  exact ising_overlap_of_cap G K h hk hl A D hall _ (fun _ ↦ 1.31)
    (pinMeanLower_131 G K h hK hh hdeg _ hl ho)
    (pinSupersolutionWith_walkBound G K hk (A ∩ D) l hl rows (by norm_num) (by norm_num) n)

end StatMech.CMR.SequentialForcing
