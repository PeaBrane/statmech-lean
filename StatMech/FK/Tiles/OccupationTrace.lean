module

public import StatMech.FK.Tiles.OccupationFibres

/-!
# From occupation odds to a switch trace bound

The density comparison follows the idea of Chang, Liu, Ma and Xu in their three-dimensional
Ising CFT work (`UniqueCFT.Analysis.OddsDensity`, revision 556d506). For FK bonds we switch
the reference smoothing only after comparing occupation fibres. This preserves the factor
in the comparison even when the reference smoothing varies across the diagram.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

/-- For fixed reference switches, exterior traces distinguish exactly the exterior open bonds. -/
theorem switchTrace_switched_eq_iff (σ : Tile M → Bool) (O A B : Finset (Tile M)) :
    switchTrace O (switched σ A) = switchTrace O (switched σ B) ↔ A ∩ O = B ∩ O := by
  rw [funext_iff, Finset.ext_iff]
  refine forall_congr' fun t ↦ ?_
  by_cases ht : t ∈ O
  · by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [switchTrace, switched, ht, ha, hb]
  simp [switchTrace, ht]

variable {I O : Finset (Tile M)} {X : (Tile M → Bool) → ℝ}

/-- A local switch observable is a local function of the occupation set on the same tiles. -/
theorem SwitchLocal.switched_eq (hX : SwitchLocal I X) (σ : Tile M → Bool)
    (A B : Finset (Tile M)) (h : A ∩ I = B ∩ I) : X (switched σ A) = X (switched σ B) := by
  apply hX
  intro t ht
  simpa only [switchTrace, ite_eq_left ht] using
    congrFun ((switchTrace_switched_eq_iff σ I A B).2 h) t

variable [NeZero M] {D : Diagram M} {lam C : ℝ} {cap : Flag M → Flag M} {σ : Tile M → Bool}

/-- Occupation odds bound the conditional FK mean of any nonnegative local observable
on every exterior switch trace by the same factor times its unconditional mean. -/
theorem traceBound_of_odds (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hx : ∀ τ, 0 ≤ X τ)
    (hX : SwitchLocal I X)
    (odds : Occupation.Odds (Occupation.table
      ((D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2)) I O) C) :
    D.TraceBound lam cap σ O X (C * D.bondMean lam cap σ X) := by
  apply (traceBound_iff h₀ h₁).2
  intro η S hS
  have hs := D.fkSum_one_pos cap σ h₀ h₁ S hS
  obtain ⟨b, hb⟩ := hS
  have hb' : switchTrace O (switched σ b) = η := (mem_filter.mp hb).2
  have he : S = univ.filter (fun A : Finset (Tile M) ↦ A ∩ O = b ∩ O) := by
    ext A
    simp only [S, mem_filter, ← hb', switchTrace_switched_eq_iff]
  rw [bondMean, ← mul_div_assoc,
    div_le_div_iff₀ hs (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty), he]
  have hw (A) : 0 ≤ (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A := by
    simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le
  simpa only [fkSum, Pi.one_apply, mul_one] using Occupation.fiber_upper hw odds
    (f := fun A ↦ X (switched σ A)) (fun _ ↦ hx _) (hX.switched_eq σ) b

end StatMech.Tiles.Diagram
