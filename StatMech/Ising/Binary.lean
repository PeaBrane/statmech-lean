module

public import StatMech.Finite.Bonds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

/-! Binary noise on edges and satisfaction signs with fixed coupling magnitudes. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E)

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign]

def coin (t : ℝ) (b : Bool) : ℝ := (1 + t * sign b) / 2

def satisfaction (J : E → Bool) (σ : V → Bool) (e : E) : Bool :=
  J e ^^ (σ (G.src e) ^^ σ (G.dst e))

def likelihood [Fintype V] [DecidableEq V] [Fintype E] (t : E → ℝ) (J : E → Bool) : ℝ :=
  ∑ σ : V → Bool, ∏ e, coin (t e) (satisfaction G J σ e)

def nonbridge [Fintype E] [DecidableEq E] (e : E) : Prop :=
  G.Linked (univ.erase e) (G.src e) (G.dst e)

def changesCycle [Fintype E] [DecidableEq E] (t v : E → ℝ) : Prop :=
  ∃ e, t e < v e ∧ nonbridge G e

end StatMech.Tilt
