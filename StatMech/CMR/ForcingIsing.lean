module

public import StatMech.Finite.Gibbs
public import StatMech.Ising.Binary
public import StatMech.Potts.HistoryComparison
import Mathlib.Tactic.NormNum

/-!
# The finite Ising law for sequential forcing

A configuration is its set of plus sites. Sorting two configurations by intersection and
union increases the sum of their ferromagnetic interaction scores. It also pairs the larger
spin at each site with the larger field, even when both fields are negative.
-/
@[expose] public section
noncomputable section
open Finset

namespace StatMech.CMR.SequentialForcing

variable {V E : Type*} [DecidableEq V]

/-- In the binary Ising convention the bit is true for a minus spin. -/
def plusSpin (X : Finset V) (x : V) : ℝ := Tilt.sign (decide (x ∉ X))

theorem plusSpin_eq (X : Finset V) (x : V) : plusSpin X x = if x ∈ X then 1 else -1 := by
  by_cases hx : x ∈ X <;> simp [plusSpin, Tilt.sign, hx]

private theorem edge_le (A B : Finset V) (x y : V) :
    plusSpin A x * plusSpin A y + plusSpin B x * plusSpin B y ≤
      plusSpin (A ⊓ B) x * plusSpin (A ⊓ B) y + plusSpin (A ⊔ B) x * plusSpin (A ⊔ B) y := by
  by_cases hax : x ∈ A <;> by_cases hbx : x ∈ B <;>
    by_cases hay : y ∈ A <;> by_cases hby : y ∈ B <;>
    norm_num [plusSpin_eq, hax, hbx, hay, hby]

private theorem field_le (A B : Finset V) (x : V) {a b : ℝ} (hab : a ≤ b) :
    a * plusSpin A x + b * plusSpin B x ≤ a * plusSpin (A ⊓ B) x + b * plusSpin (A ⊔ B) x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [plusSpin_eq, ha, hb]
  rw [← sub_eq_add_neg]
  exact (add_le_of_nonpos_right (sub_nonpos.mpr hab)).trans hab

variable [Fintype V] [Fintype E] (G : Network V E) (K : E → ℝ) (h : V → ℝ)

/-- Minus the Hamiltonian with inverse temperature absorbed into the couplings and fields. -/
def isingScore (X : Finset V) : ℝ :=
  (∑ e, K e * (plusSpin X (G.src e) * plusSpin X (G.dst e))) + ∑ x, h x * plusSpin X x

/-- Finite Ising weight on the full space of plus sets. -/
def ising : Weight (Finset V) := Weight.gibbs 1 (isingScore G K h)

theorem ising_mass_pos (X : Finset V) : 0 < (ising G K h).mass X :=
  Real.exp_pos _

/-- Increasing the external field gives Holley comparison at fixed ferromagnetic couplings. -/
theorem ising_holley_of_le {g : V → ℝ} (hK : ∀ e, 0 ≤ K e) (hh : h ≤ g) :
    Reveal.Holley (ising G K h) (ising G K g) := by
  intro A B
  simp only [ising, Weight.gibbs, one_mul, ← Real.exp_add, Real.exp_le_exp, isingScore]
  conv_lhs => rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  simp only [← sum_add_distrib]
  apply add_le_add
  · refine sum_le_sum fun e _ ↦ ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (edge_le A B _ _) (hK e)
  exact sum_le_sum fun x _ ↦ field_le A B x (hh x)

/-- The lattice condition for sequential forcing requires no sign restriction on the field. -/
theorem ising_holley (hK : ∀ e, 0 ≤ K e) : Reveal.Holley (ising G K h) (ising G K h) :=
  ising_holley_of_le G K h hK le_rfl

end StatMech.CMR.SequentialForcing
