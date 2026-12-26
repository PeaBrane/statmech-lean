module

public import StatMech.FK.Tiles.RootDensity
import StatMech.Potts.Association

/-!
# Lower density of switch traces under the FK law

An occupation odds bound compares the joint trace probability with the product of
the marginals. Only the full partition function needs to be positive. The screening
test may use the bond network itself or detach a shared vertex.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram
open Occupation

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {σ : Tile M → Bool} {lam C : ℝ} {I R : Finset (Tile M)}

private theorem bond_mass_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (A : Finset (Tile M)) :
    0 < (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A := by
  simpa [fkSum] using D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)

/-- The lower comparison keeps the odds constant, even on empty trace events. -/
theorem traceLower_of_odds (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (odds : Odds (table ((D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2))
      I Rᶜ) C) : TraceLower (D.bondMean lam cap σ) I R C := by
  intro η ξ
  have hz := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
  rw [bondMean, bondMean, bondMean, div_mul_div_comm, ← div_div, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hz, div_le_iff₀ hz]
  let w := (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2)
  let f := fun A ↦ if switchTrace I (switched σ A) = ξ then (1 : ℝ) else 0
  let S := univ.filter fun A ↦ switchTrace Rᶜ (switched σ A) = η
  suffices (∑ A, w A * f A) * (∑ A ∈ S, w A) ≤ C * (∑ A ∈ S, w A * f A) * (∑ A, w A) by
    simpa only [fkSum, w, f, S, sum_filter, Pi.one_apply, ite_and, mul_ite, mul_one, mul_zero]
      using this
  by_cases hS : S.Nonempty
  · obtain ⟨b, hb⟩ := hS
    have he : S = univ.filter (fun A ↦ A ∩ Rᶜ = b ∩ Rᶜ) := by
      have hb' : switchTrace Rᶜ (switched σ b) = η := (mem_filter.mp hb).2
      ext A
      simp only [S, mem_filter, ← hb', switchTrace_switched_eq_iff]
    rw [he]
    refine fiber_lower (fun A ↦ (bond_mass_pos h₀ h₁ A).le) odds
      (fun _ ↦ ite_nonneg zero_le_one le_rfl) ?_ b
    intro A B h
    rw [(switchTrace_switched_eq_iff σ I A B).2 h]
  simp [not_nonempty_iff_eq_empty.mp hS]

/-- Screening of disjoint inner and exterior bonds implies the lower trace comparison. -/
theorem traceLower_of_barrier (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (disj : Disjoint I Rᶜ)
    (hC : 0 ≤ C)
    (bar : Barrier (D.network cap σ) (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) I Rᶜ C) :
    TraceLower (D.bondMean lam cap σ) I R C := by
  obtain ⟨key, good, sp, h⟩ := bar.split
  have hd := TorusStencil.fugacity h₀ h₁
  have pos := bond_mass_pos (D := D) (cap := cap) (σ := σ) h₀ h₁
  have lat := (D.network cap σ).fkMass_fkg (v := fun _ ↦ 2 * cos lam)
    (fun _ ↦ zero_le_one.trans hd) (one_le_pow₀ (n := 2) hd)
  exact traceLower_of_odds h₀ h₁ (odds_of_corners (table_pos pos disj)
    (table_ordered (fun A ↦ (pos A).le) lat) (corners_of_screen pos lat sp hC h))

end StatMech.Tiles.Diagram
