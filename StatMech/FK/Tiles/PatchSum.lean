module

public import StatMech.FK.Tiles.TraceLimit

/-!
# Local arrow sums on unions of empty loops

Extend the coloring by false only to evaluate formulas on the ambient flag type.
On a closed set, all the tested colors belong to the set.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M]

/-- The two neighbors of every flag are present. -/
def LoopClosed (σ : Tile M → Bool) (A : Finset (Flag M)) : Prop :=
  ∀ f ∈ A, pass σ f ∈ A ∧ opp f ∈ A

/-- Flags carrying the only deviations from the empty arrow calculation. -/
def SupportedOn (D : Diagram M) (F : Finset (Flag M)) : Prop :=
  ∀ f, f ∉ F → D.wall f = false ∧ D.source f = none ∧ D.string f = 0

/-- A color assignment with dummy values on the complement. -/
def padded (A : Finset (Flag M)) (c : ↥A → Bool) (f : Flag M) : Bool :=
  if h : f ∈ A then c ⟨f, h⟩ else false

/-- Arrow constraints restricted to one region. -/
def ValidOn (D : Diagram M) (σ : Tile M → Bool) (A : Finset (Flag M))
    (c : Flag M → Bool) : Prop :=
  ∀ f ∈ A, c (pass σ f) = !c f ∧ (D.wall f = false →
    match D.source f with
    | none => c (opp f) = !c f
    | some s => c f = s.1)

/-- Sum over local orientations, without tile coefficients. -/
def arrowPatch (D : Diagram M) (lam : ℝ) (σ : Tile M → Bool) (A : Finset (Flag M)) : ℂ :=
  ∑ c : ↥A → Bool, if D.ValidOn σ A (padded A c) then
    ∏ f ∈ A, D.flagWeight lam σ f (padded A c f) else 0

omit [NeZero M] in
@[simp] theorem padded_mem {A : Finset (Flag M)} {f : Flag M} (hf : f ∈ A) (c : ↥A → Bool) :
    padded A c f = c ⟨f, hf⟩ := dite_eq_left hf

end StatMech.Tiles.Diagram
