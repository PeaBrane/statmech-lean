module

public import StatMech.CMR.Cut

/-! CMR blue edges for signed couplings. The Boolean η encodes the sign of J
and k is β|J|. The choice of η at a zero coupling has no effect. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

def edgeWeight (k : ℝ) (η a : Bool) := exp (k * spin (η ^^ a))

/-- Conditional on the spin pair, the blue indicators are independent.
Here a and b are the two endpoint products, in Boolean coordinates. -/
def blue (k : ℝ) (η a b : Bool) : ℝ :=
  if a = η ∧ b = η then 1 - exp (-4 * k) else 0

theorem blue_range {k : ℝ} (hk : 0 ≤ k) (η a b : Bool) :
    0 ≤ blue k η a b ∧ blue k η a b ≤ 1 := by
  unfold blue
  split
  · have h : exp (-4*k) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith [exp_pos (-4*k)]
  · exact ⟨le_rfl, zero_le_one⟩

theorem edge_expansion (k : ℝ) (η a : Bool) :
    edgeWeight k η a = cosh k * (1 + spin η * tanh k * spin a) := by
  rw [edgeWeight, ← show Tilt.sign = spin from rfl, Tilt.sign_xor]
  have hp := cosh_pos k
  cases η <;> cases a <;>
    simp [Tilt.sign, tanh_eq_sinh_div_cosh] <;>
    first | rw [← cosh_add_sinh k] | rw [← cosh_sub_sinh k]
  all_goals field_simp
  all_goals ring

/-- Equation (5). Once the edge is closed in blue, only its two overlaps matter. -/
theorem closed_edge (k : ℝ) (η a b : Bool) :
    edgeWeight k η a * edgeWeight k η b * (1 - blue k η a b) =
      exp (-k) * cosh k * (1 - spin (a ^^ b) * tanh k) := by
  have hp := cosh_pos k
  have h4 : exp k * exp k * exp (-(4*k)) = exp (-k) * exp (-k) := by
    simp only [← exp_add]
    congr 1
    ring
  cases η <;> cases a <;> cases b <;>
    norm_num [edgeWeight, blue, spin, Tilt.sign, tanh_eq_sinh_div_cosh] <;>
    field_simp <;> nlinarith [cosh_add_sinh k, cosh_sub_sinh k, congrArg (exp (-k) * ·) (cosh_sub_sinh k)]

variable {V E : Type*} (G : Network V E) (k : E → ℝ) (η : E → Bool)

/-- Single-replica Boltzmann weight in a zero field. -/
def boltzmann [Fintype E] (σ : V → Bool) : ℝ :=
  ∏ e, edgeWeight (k e) (η e) (σ (G.src e) ^^ σ (G.dst e))

def openProb (σ τ : V → Bool) (e : E) : ℝ :=
  blue (k e) (η e) (σ (G.src e) ^^ σ (G.dst e)) (τ (G.src e) ^^ τ (G.dst e))

variable [Fintype E] [DecidableEq E]

def bondMass (σ τ : V → Bool) (A : Finset E) : ℝ :=
  ∏ e, if e ∈ A then openProb G k η σ τ e else 1 - openProb G k η σ τ e

/-- Internal connectivity of the proposed cluster, with a specified root. -/
def connectedMass (o : V) (σ τ : V → Bool) : ℝ := by
  classical
  exact ∑ A : Finset E, if ∀ v, G.Linked A o v then bondMass G k η σ τ A else 0

def inside (o : V) (σ τ : V → Bool) : ℝ :=
  boltzmann G k η σ * boltzmann G k η τ * connectedMass G k η o σ τ

theorem inside_nonneg (hk : ∀ e, 0 ≤ k e) (o : V) (σ τ : V → Bool) :
    0 ≤ inside G k η o σ τ := by
  have h (s : V → Bool) : 0 ≤ boltzmann G k η s :=
    prod_nonneg fun _ _ => (exp_pos _).le
  apply mul_nonneg (mul_nonneg (h _) (h _))
  unfold connectedMass
  apply sum_nonneg
  intro A _
  split
  · apply prod_nonneg
    intro e _
    have h' : 0 ≤ openProb G k η σ τ e ∧ openProb G k η σ τ e ≤ 1 :=
      blue_range (hk e) _ _ _
    split
    · exact h'.1
    · exact sub_nonneg.mpr h'.2
  · exact le_rfl

theorem inside_constant (o : V) (σ τ : V → Bool) (h : inside G k η o σ τ ≠ 0) (v : V) :
    (σ o ^^ τ o) = (σ v ^^ τ v) := by
  classical
  by_contra hne
  apply h
  unfold inside connectedMass
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro A _
  split
  next ha =>
    by_contra hA
    apply hne
    refine G.eq_of_compatible A (σ := fun i => σ i ^^ τ i) ?_ (ha v)
    intro e he
    have hp : openProb G k η σ τ e ≠ 0 := by
      intro hz
      apply hA
      exact prod_eq_zero (mem_univ e) (by simp [he, hz])
    unfold openProb blue at hp
    split at hp
    next ht =>
      have hx (a b c d : Bool) : (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by
        cases a <;> cases b <;> cases c <;> cases d <;> decide
      exact hx _ _ _ _ (ht.1.trans ht.2.symm)
    · contradiction
  · rfl

def reverse (τ : V → Bool) : V → Bool := fun i => !(τ i)

theorem inside_reverse (o : V) (σ τ : V → Bool) :
    inside G k η o σ (reverse τ) = inside G k η o σ τ := by
  have hx (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by cases a <;> cases b <;> rfl
  simp only [inside, boltzmann, connectedMass, bondMass, openProb, reverse, hx]

end StatMech.CMR
