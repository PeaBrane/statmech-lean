module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The level-six spin polynomial

The Ward recurrence for the eleven terms in (7.2) yields the six possible
outgoing Kac weights of (7.4). The recurrence is an explicit hypothesis
on the reduced three-point coefficients, separate from the null relation.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState

/-- Weight in the Kac parameter at central charge 4/5. -/
def kacWeight (x : ℂ) : ℂ := (x ^ 2 - 1) / 120

/-- Prepending a negative mode sees the total level of the suffix. -/
def wardFactor (a b : ℂ) (n level : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (((n : ℂ) - 1) * a - (b - a - 1 / 15) + level)

/-- Reduced coefficient with the primary matrix element normalized to one. -/
def spinWard (a b : ℂ) : List ℕ → ℂ
  | [] => 1
  | n :: w => wardFactor a b n w.sum * spinWard a b w

/-- The eleven coefficients in the level-six relation, with words ordered
from the outermost mode to the innermost one. -/
def spinCombination (f : List ℕ → ℂ) : ℂ :=
  10125 * f [1, 1, 1, 1, 1, 1] + (-103950) * f [2, 1, 1, 1, 1] +
  156240 * f [2, 2, 1, 1] + (-55296) * f [2, 2, 2] +
  91350 * f [3, 1, 1, 1] + 35880 * f [3, 2, 1] + (-81640) * f [3, 3] +
  (-232200) * f [4, 1, 1] + 229200 * f [4, 2] + (-26880) * f [5, 1] + 94560 * f [6]

def spinPolynomial (a b : ℂ) : ℂ := spinCombination (spinWard a b)

/-- The factor for two opposite shifts of magnitude `j`. -/
def spinQuadratic (a b j : ℂ) :=
  (b - a - j ^ 2 / 120) ^ 2 - 4 * j ^ 2 * (120 * a + 1) / 120 ^ 2

theorem spinPolynomial_factor (a b : ℂ) :
    spinPolynomial a b =
      10125 * spinQuadratic a b 4 * spinQuadratic a b 6 * spinQuadratic a b 16 := by
  norm_num [spinPolynomial, spinCombination, spinWard, wardFactor, spinQuadratic]
  ring

private theorem split_quadratic (x b j : ℂ) :
    spinQuadratic (kacWeight x) b j = (b - kacWeight (x - j)) * (b - kacWeight (x + j)) := by
  unfold spinQuadratic kacWeight
  ring

theorem spinPolynomial_kac (x b : ℂ) :
    spinPolynomial (kacWeight x) b = 10125 *
      (b - kacWeight (x - 16)) * (b - kacWeight (x - 6)) * (b - kacWeight (x - 4)) *
      (b - kacWeight (x + 4)) * (b - kacWeight (x + 6)) * (b - kacWeight (x + 16)) := by
  simp only [spinPolynomial_factor, split_quadratic]
  ring

/-- A necessary condition on the two weights of a nonzero primary matrix element. -/
def SpinShift (x b : ℂ) : Prop :=
  b = kacWeight (x - 16) ∨ b = kacWeight (x - 6) ∨ b = kacWeight (x - 4) ∨
  b = kacWeight (x + 4) ∨ b = kacWeight (x + 6) ∨ b = kacWeight (x + 16)

theorem spinPolynomial_zero_iff (x b : ℂ) : spinPolynomial (kacWeight x) b = 0 ↔ SpinShift x b := by
  rw [spinPolynomial_kac]
  norm_num [SpinShift, mul_eq_zero, sub_eq_zero, or_assoc]

theorem kacWeight_eq_iff (x y : ℂ) : kacWeight x = kacWeight y ↔ x = y ∨ x = -y := by
  rw [kacWeight, kacWeight, div_left_inj₀ (by norm_num : (120 : ℂ) ≠ 0),
    sub_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

/-- The sign of the outgoing integer label is immaterial. -/
theorem spinShift_int_iff (x y : ℤ) :
    SpinShift x (kacWeight y) ↔
      ∃ j ∈ ([-16, -6, -4, 4, 6, 16] : List ℤ), y = x + j ∨ y = -(x + j) := by
  simp [SpinShift, kacWeight_eq_iff, List.mem_cons, or_and_right, exists_or, sub_eq_add_neg]
  norm_cast

theorem SpinShift.parity {x y : ℤ} (h : SpinShift x (kacWeight y)) : y % 2 = x % 2 := by
  obtain ⟨j, hj, he⟩ := (spinShift_int_iff x y).mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  omega

/-- The reduced Ward identity is needed only on positive mode indices
through level six, and only for the chosen pair of primary states. -/
def ReducedWard (a b : ℂ) (f : List ℕ → ℂ) : Prop :=
  ∀ n w, 0 < n → (∀ k ∈ w, 0 < k) → n + w.sum ≤ 6 →
    f (n :: w) = wardFactor a b n w.sum * f w

namespace ReducedWard
variable {a b x : ℂ} {f : List ℕ → ℂ}

theorem eval (h : ReducedWard a b f) (l : List ℕ) (hp : ∀ k ∈ l, 0 < k) (hl : l.sum ≤ 6) :
    f l = spinWard a b l * f [] := by
  induction l with
  | nil => simp [spinWard]
  | cons n w ih =>
    simp only [List.forall_mem_cons] at hp
    rw [List.sum_cons] at hl
    rw [h n w hp.1 hp.2 hl, ih hp.2 (by omega), spinWard, mul_assoc]

private theorem eval_cons (h : ReducedWard a b f) (n : ℕ) (w : List ℕ)
    (hp : ∀ k ∈ n :: w, 0 < k) (hl : (n :: w).sum ≤ 6) :
    f (n :: w) = spinWard a b (n :: w) * f [] := h.eval _ hp hl

/-- The level-six combination is the polynomial times the primary coefficient. -/
theorem combination (h : ReducedWard a b f) :
    spinCombination f = spinPolynomial a b * f [] := by
  unfold spinPolynomial spinCombination
  simp (disch := decide) only [h.eval_cons]
  ring

theorem shift (h : ReducedWard (kacWeight x) b f)
    (hz : spinCombination f = 0) (hn : f [] ≠ 0) : SpinShift x b := by
  rw [h.combination] at hz
  exact (spinPolynomial_zero_iff x b).mp ((mul_eq_zero.mp hz).resolve_right hn)

end ReducedWard
end StatMech.ThreeState
