module

public import StatMech.Finite.Bonds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! Finite currents with the parity of each multiplicity retained. A second bit records
whether either current traverses an edge. This distinguishes unused edges from positive
even multiplicities without having to reindex infinite sums in the switching lemma. -/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.RandomCurrent

abbrev Bit := ZMod 2

variable {V E : Type*}

def pair (x y : V) : (V → Bit) → Bit := fun σ => σ x + σ y

def single (t : ℝ) (p : Bit) : ℝ :=
  if p = 0 then Real.cosh t else Real.sinh t

/-- The only closed configuration has both multiplicities zero, with weight one.
On edges outside the smaller graph the first current has coupling zero. -/
def joint (t : ℝ) (inside : Bool) (p r : Bit) (b : Bool) : ℝ :=
  let closed : ℝ := if p = 0 ∧ r = 0 then 1 else 0
  if b then single (if inside then t else 0) p * single t r - closed else closed

variable [Fintype E] [DecidableEq E]

/-- Sources represented by their action on vertex colorings modulo two. -/
def flux (G : Network V E) (p : E → Bit) : (V → Bit) → Bit :=
  fun σ => ∑ e, p e * (σ (G.src e) + σ (G.dst e))

def mass (J : E → ℝ) (p : E → Bit) : ℝ := ∏ e, single (J e) (p e)

def Z (G : Network V E) (J : E → ℝ) (a : (V → Bit) → Bit) : ℝ :=
  ∑ p : E → Bit, if flux G p = a then mass J p else 0

def corr (G : Network V E) (J : E → ℝ) (a : (V → Bit) → Bit) : ℝ :=
  Z G J a / Z G J 0

def bonds (I : Finset E) (b : E → Bool) : Finset E := I.filter (fun e => b e = true)


def mask (I : Finset E) (J : E → ℝ) : E → ℝ := fun e => if e ∈ I then J e else 0

def jointMass (J : E → ℝ) (I : Finset E) (p r : E → Bit) (b : E → Bool) : ℝ :=
  ∏ e, joint (J e) (decide (e ∈ I)) (p e) (r e) (b e)

/-- Unnormalized law of the occupied edge set at fixed sources. -/
def sector (G : Network V E) (J : E → ℝ) (I : Finset E)
    (a c : (V → Bit) → Bit) (b : E → Bool) : ℝ :=
  ∑ p : E → Bit, ∑ r : E → Bit,
    if flux G p = a ∧ flux G r = c then jointMass J I p r b else 0

end StatMech.RandomCurrent
