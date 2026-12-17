module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The numerical implication in OpenAI 223a §9.3, (9.5)–(9.7).
A certificate specifies how copies split, pairs of opposite parity at each leaf,
and an upper bound on each leaf's log cost. Constructing such a certificate for
the FK diagrams requires geometric estimates outside this file. -/
@[expose] public section
open Finset Real
namespace StatMech.FK

variable {I : Type*} [Fintype I]

/-- Each split has equal weights. The two children together carry twice as many
copies of each feature as their parent. In a terminal diagram each parity pair
pays its baseline twice and the wrong-copy charge once. -/
inductive ReflectionBound (base extra : I → ℝ) (ε : ℝ) : (I → ℕ) → ℝ → Prop where
  | leaf (pairs : I → ℕ) {L : ℝ}
      (bound : L ≤ (∑ i, (pairs i : ℝ) * (2 * base i + extra i)) + ε) :
      ReflectionBound base extra ε (fun i ↦ 2 * pairs i) L
  | split {n l r : I → ℕ} {L x y : ℝ}
      (copies : ∀ i, l i + r i = 2 * n i) (bound : L ≤ (x + y) / 2)
      (left : ReflectionBound base extra ε l x) (right : ReflectionBound base extra ε r y) :
      ReflectionBound base extra ε n L

/-- The error is paid once under averaging, regardless of tree depth and balance. -/
theorem ReflectionBound.cost {base extra : I → ℝ} {ε L : ℝ} {n : I → ℕ}
    (h : ReflectionBound base extra ε n L) :
    L ≤ (∑ i, (n i : ℝ) * (base i + extra i / 2)) + ε := by
  induction h with
  | leaf pairs bound =>
    apply bound.trans
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun i _ ↦ by push_cast; ring
  | @split n l r L x y copies bound _ _ hl hr =>
    have he : (∑ i, (l i : ℝ) * (base i + extra i / 2)) +
        (∑ i, (r i : ℝ) * (base i + extra i / 2)) =
        2 * ∑ i, (n i : ℝ) * (base i + extra i / 2) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hc : (l i : ℝ) + r i = 2 * n i := by exact_mod_cast copies i
      rw [← add_mul, hc, mul_assoc]
    linarith

/-- Three s-mark pairs, one t-mark pair and the two lists of endpoint charges.
The two lists enter only through their total costs A and B. -/
def bankCharges (P D A B : ℝ) : Fin 6 → ℝ := ![2*P, 2*P, 2*P, 2*D, A, B]

/-- Equation (9.7) with explicit errors. The inputs are (3.6), (3.8) for each
charge list, and the paired-leaf estimates of (9.5). -/
theorem reflection_saving {P D A B C₀ C₁ ε L : ℝ} {base : Fin 6 → ℝ}
    (h : ReflectionBound base (bankCharges P D A B) ε (fun _ ↦ 1) L)
    (hc₀ : 0 ≤ C₀) (hc₁ : 0 ≤ C₁) (h36 : 2*P + 2*D + 4*(C₀+C₁) ≤ ε)
    (hA : P + A ≤ ε) (hB : P + B ≤ ε) :
    L ≤ (∑ i, base i) + P + 5 * ε / 2 := by
  have hcost := h.cost
  simp only [Nat.cast_one, one_mul, sum_add_distrib] at hcost
  have he : ∑ i, bankCharges P D A B i / 2 = 3*P + D + (A+B)/2 := by
    simp [bankCharges, Fin.sum_univ_succ]
    ring
  rw [he] at hcost
  linarith

/-- With a logarithmically negative P and small enough errors the certified
ratio is at most n raised to a strictly negative power. -/
theorem reflection_power_bound {P D A B C₀ C₁ ε L n c : ℝ} {base : Fin 6 → ℝ}
    (h : ReflectionBound base (bankCharges P D A B) ε (fun _ ↦ 1) L)
    (hc₀ : 0 ≤ C₀) (hc₁ : 0 ≤ C₁) (h36 : 2*P + 2*D + 4*(C₀+C₁) ≤ ε)
    (hA : P + A ≤ ε) (hB : P + B ≤ ε)
    (hn : 1 < n) (hc : 0 < c) (hp : P ≤ -c * log n) (he : 5 * ε ≤ c * log n) :
    exp L / exp (∑ i, base i) ≤ n ^ (-(c / 2)) ∧ n ^ (-(c / 2)) < 1 := by
  have hn' := zero_lt_one.trans hn
  rw [← exp_sub, rpow_def_of_pos hn', exp_lt_one_iff, exp_le_exp]
  exact ⟨by linarith [reflection_saving h hc₀ hc₁ h36 hA hB],
    mul_neg_of_pos_of_neg (log_pos hn) (neg_neg_of_pos (half_pos hc))⟩

/-- With only two s-marks the same scalar comparisons allow zero saving
even at zero error and arbitrarily negative P. This is a statement about the
inequalities alone, and does not construct or rule out any FK diagram. -/
theorem two_marks_can_saturate (P : ℝ) (hp : P < 0) :
    ∃ D A B : ℝ, 0 ≤ D ∧ 2*P + 2*D ≤ 0 ∧ P + A ≤ 0 ∧ P + B ≤ 0 ∧
      2*P + D + (A + B) / 2 = 0 := by
  exact ⟨-P, -P, -P, by linarith, by linarith, by linarith, by linarith, by ring⟩

end StatMech.FK
