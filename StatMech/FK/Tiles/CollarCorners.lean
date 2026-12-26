module

public import StatMech.FK.Tiles.OccupationTrace
public import StatMech.FK.Tiles.OccupationMinors
public import StatMech.FK.Tiles.OccupationCorners
public import StatMech.FK.Tiles.SiteBoxes
public import StatMech.FK.Tiles.Checker
import StatMech.Potts.Association

/-!
# A four-pattern test for a physical FK collar

The extreme-pattern argument of Chang, Liu, Ma and Xu applies to the
reference FK mass after marginalizing the unobserved bonds. Here the
lattice condition is available for all real cluster weights at least one.
Only the corner estimate, at the physical inner and outer supports, is
left to the crossing argument. This does not assume an order on caps.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tiles.Diagram
open Occupation

variable {M : ℕ} [NeZero M] {D : Diagram M} {lam C L : ℝ}
  {cap : Flag M → Flag M} {σ : Tile M → Bool} {I O : Finset (Tile M)}
  {X : (Tile M → Bool) → ℝ} {r : ℕ}

/-- The middle bonds are summed out with all their actual incidences,
including any identifications made in the reference graph. -/
def cornerTest (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (I O : Finset (Tile M)) (C : ℝ) : Prop :=
  Corners (table ((D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2)) I O) C

theorem traceBound_of_corners (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hx : ∀ τ, 0 ≤ X τ) (hX : SwitchLocal I X) (disj : Disjoint I O)
    (h : D.cornerTest lam cap σ I O C) :
    D.TraceBound lam cap σ O X (C * D.bondMean lam cap σ X) := by
  have hd : 1 ≤ 2 * cos lam := by
    have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at hc
    linarith
  have pos (A) : 0 < (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A := by
    simpa [fkSum] using D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)
  refine traceBound_of_odds h₀ h₁ hx hX
    (odds_of_corners (table_pos pos disj) (table_ordered (fun A ↦ (pos A).le) ?_) h)
  exact (D.network cap σ).fkMass_fkg (fun _ ↦ zero_le_one.trans hd) (one_le_pow₀ hd)

/-- The exact collar field of the leaf test, including the checkerboard
smoothing and the unchanged multiplicative constant. -/
theorem Regular.collar_of_corners (reg : D.Regular r) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (test : ∀ i ∈ D.sites, D.cornerTest lam cap (checker reg.even 0)
      (D.siteSupport r i) (siteBox r i)ᶜ (exp L)) :
    ∀ i ∈ D.sites, D.TraceBound lam cap (checker reg.even 0) (siteBox r i)ᶜ
      (D.siteFactor lam r i) (exp L * D.bondMean lam cap (checker reg.even 0)
        (D.siteFactor lam r i)) := by
  intro i hi
  apply traceBound_of_corners h₀ h₁ (D.siteFactor_nonneg h₀ h₁ r i)
    (D.siteFactor_local lam r i) _ (test i hi)
  exact disjoint_left.mpr fun _ ha hb ↦ (mem_compl.mp hb) (reg.collarRegions.contains i hi ha)

end StatMech.Tiles.Diagram
