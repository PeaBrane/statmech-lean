module

public import StatMech.Ising.Binary
public import StatMech.Finite.Gibbs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Powerset

/-! Boundary moments of an exterior spin system. The index of a mark is
the edge crossing the cut, so two marks can represent the same site. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

abbrev spin := Tilt.sign

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

/-- Unnormalized moment. An extra insertion Y = 1 or Y = σᵧ is convenient. -/
def moment (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) (F : Finset E) : ℝ :=
  ∑ σ, w σ * Y σ * ∏ e ∈ F, X e σ

def coeff (t : E → ℝ) (F : Finset E) : ℝ := ∏ e ∈ F, t e

def evenSum (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) : ℝ :=
  ∑ F : Finset E, if Even F.card then coeff t F * (moment w X (fun _ => 1) F)^2 else 0

def oddSum (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) : ℝ :=
  ∑ F : Finset E, if Odd F.card then coeff t F * (moment w X Y F)^2 else 0

/-- Residual product across the closed cut for a given interior overlap sign. -/
def cutWeight (t : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ)
    (b : Bool) (σ τ : Ω) : ℝ :=
  w σ * w τ * ∏ e, (1 - spin b * t e * X e σ * X e τ)

def oddLinear (t ε : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ) : ℝ :=
  ∑ F : Finset E, if Odd F.card then coeff ε F * coeff t F * moment w X Y F else 0

def prefactor (k : E → ℝ) : ℝ := ∏ e, cosh (k e)

def scale (k : E → ℝ) : ℝ := exp (-(∑ e, k e)) * prefactor k

def activity (k : E → ℝ) (e : E) : ℝ := tanh (k e)

end StatMech.CMR
