module

public import StatMech.FK.Tiles.Extraction

/-!
# Recording the type of every extraction

A single tree determines a function of a test parameter t. Its values at 1 and −1
are twice the expected numbers of the respective extracted markers. Its value at 0
counts the extractions of either type. Only the actual parameter ρ enters the cost.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

/-- An axis cut or a labelled extraction on the same combinations and leaves as a scheme.
The step predicate can additionally require geometric evidence about the pivot. -/
inductive Tally (r : ℕ) (step : Bool → Comb M → ℝ → Comb M → Comb M → Prop) :
    Comb M → ℝ → List (ℝ × Comb M) → (ℝ → ℝ) → Prop
  | leaf (N : Comb M) : Tally r step N 0 [(1, N)] (fun _ ↦ 0)
  | cut {N A B e₁ e₂ L₁ L₂ u v} (h : Axis r N A B)
      (hl : Tally r step A e₁ L₁ u) (hr : Tally r step B e₂ L₂ v) :
      Tally r step N ((e₁ + e₂) / 2) ((L₁ ++ L₂).map fun p ↦ (p.1 / 2, p.2))
        (fun t ↦ (u t + v t) / 2)
  | extract {c N A B e e₁ e₂ L₁ L₂ u v} (h : step c N e A B)
      (hl : Tally r step A e₁ L₁ u) (hr : Tally r step B e₂ L₂ v) :
      Tally r step N (e + (e₁ + e₂) / 2) ((L₁ ++ L₂).map fun p ↦ (p.1 / 2, p.2))
        (fun t ↦ insertion t c + (u t + v t) / 2)

variable {r n : ℕ} {C ρ : ℝ} {N : Comb M} {e : ℝ} {L : List (ℝ × Comb M)} {u : ℝ → ℝ}
  {step : Bool → Comb M → ℝ → Comb M → Comb M → Prop}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

/-- Forget the labels and charge each extraction its actual rate. -/
theorem Tally.scheme (q : Tally r step N e L u)
    (h : ∀ {c N e A B}, step c N e A B → Ext N e A B ∧ e ≤ C - insertion ρ c * log n) :
    Scheme r Ext N e L ∧ e ≤ u 0 * C - u ρ * log n := by
  induction q with
  | leaf => exact ⟨.leaf _, by simp⟩
  | cut ha _ _ ih₁ ih₂ =>
    cases ha with
    | cut axis k hN hk hA hB =>
      exact ⟨.cut axis k hN hk hA hB ih₁.1 ih₂.1, by linarith only [ih₁.2, ih₂.2]⟩
  | @extract c _ _ _ _ _ _ _ _ _ _ hs _ _ ih₁ ih₂ =>
    have hi : insertion 0 c = 1 := by simp [insertion]
    refine ⟨.extract (h hs).1 ih₁.1 ih₂.1, ?_⟩
    simp only [hi]
    linarith only [ih₁.2, ih₂.2, (h hs).2]

end StatMech.Tiles.Diagram
