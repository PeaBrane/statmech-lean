module

public import StatMech.RandomCurrent.Common
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Local identities for the double current. Summing out the occupied bonds restores
the product of the two source partition functions on a nested pair of graphs. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

theorem single_nonneg {t : ℝ} (h : 0 ≤ t) (p : Bit) : 0 ≤ single t p := by
  unfold single
  split
  · exact (Real.cosh_pos _).le
  · exact Real.sinh_nonneg_iff.mpr h

theorem joint_nonneg {t : ℝ} (h : 0 ≤ t) (i : Bool) (p r : Bit) (b : Bool) :
    0 ≤ joint t i p r b := by
  by_cases hc : p = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := hc
    cases b
    · simp [joint]
    simp only [joint, single, and_self, ite_true, sub_nonneg]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  cases b
  · simp [joint, hc]
  simp only [joint, ite_true, ite_eq_right hc, sub_zero]
  exact mul_nonneg (single_nonneg (by split <;> simp [h]) _) (single_nonneg h _)

theorem joint_closed {t : ℝ} {i : Bool} {p r : Bit} (h : joint t i p r false ≠ 0) :
    p = 0 ∧ r = 0 := by
  by_contra hn
  exact h (by simp [joint, hn])

theorem joint_outside {t : ℝ} {p r : Bit} {b : Bool} (h : joint t false p r b ≠ 0) :
    p = 0 := by
  by_contra hn
  exact h (by simp [joint, single, hn])

/-- Switching both parities on an occupied interior edge preserves its weight. -/
theorem joint_flip (t : ℝ) (p r d : Bit) :
    joint t true (p + d) (r + d) true = joint t true p r true := by
  have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  have two : (1 : Bit) + 1 = 0 := by decide
  rcases bit d with rfl | rfl
  · simp
  rcases bit p with rfl | rfl <;> rcases bit r with rfl | rfl <;>
    simp [joint, single, two, ← sq, Real.cosh_sq, mul_comm]

theorem sum_joint (t : ℝ) (i : Bool) (p r : Bit) :
    ∑ b, joint t i p r b = single (if i then t else 0) p * single t r := by
  simp [joint]

variable {V E : Type*} [Fintype E]

theorem mass_nonneg {J : E → ℝ} (h : ∀ e, 0 ≤ J e) (p : E → Bit) :
    0 ≤ mass J p :=
  prod_nonneg fun e _ ↦ single_nonneg (h e) _

variable [DecidableEq E]

theorem Z_nonneg (G : Network V E) {J : E → ℝ} (h : ∀ e, 0 ≤ J e) (a : (V → Bit) → Bit) :
    0 ≤ Z G J a := by
  unfold Z
  exact sum_nonneg fun p _ ↦ by split; exact mass_nonneg h p; exact le_rfl

theorem Z_zero_pos (G : Network V E) {J : E → ℝ} (h : ∀ e, 0 ≤ J e) : 0 < Z G J 0 := by
  unfold Z
  refine sum_pos' (fun p _ ↦ ?_) ⟨0, mem_univ _, ?_⟩
  · split
    · exact mass_nonneg h p
    · exact le_rfl
  rw [ite_eq_left (show flux G 0 = 0 by funext σ; simp [flux])]
  exact prod_pos fun e _ ↦ by simpa [single] using Real.cosh_pos (J e)

theorem jointMass_nonneg {J : E → ℝ} (h : ∀ e, 0 ≤ J e) (I : Finset E)
    (p r : E → Bit) (b : E → Bool) : 0 ≤ jointMass J I p r b :=
  prod_nonneg fun e _ ↦ joint_nonneg (h e) _ _ _ _

theorem jointMass_ne {J : E → ℝ} {I : Finset E} {p r : E → Bit} {b : E → Bool}
    (h : jointMass J I p r b ≠ 0) (e : E) :
    joint (J e) (decide (e ∈ I)) (p e) (r e) (b e) ≠ 0 :=
  prod_ne_zero_iff.mp h e (mem_univ _)

theorem jointMass_supported {J : E → ℝ} {I : Finset E} {p r : E → Bit} {b : E → Bool}
    (h : jointMass J I p r b ≠ 0) (e : E) (he : e ∉ bonds I b) : p e = 0 := by
  have hj := jointMass_ne h e
  by_cases hi : e ∈ I
  · have hb : b e = false := by simpa [bonds, hi] using he
    rw [hb] at hj
    exact (joint_closed hj).1
  rw [decide_eq_false hi] at hj
  exact joint_outside hj

theorem sector_nonneg (G : Network V E) {J : E → ℝ} (h : ∀ e, 0 ≤ J e) (I : Finset E)
    (a c : (V → Bit) → Bit) (b : E → Bool) : 0 ≤ sector G J I a c b := by
  unfold sector
  refine sum_nonneg fun p _ ↦ sum_nonneg fun r _ ↦ ?_
  split
  · exact jointMass_nonneg h I p r b
  · exact le_rfl

theorem sum_jointMass (J : E → ℝ) (I : Finset E) (p r : E → Bit) :
    ∑ b, jointMass J I p r b = mass (mask I J) p * mass J r := by
  unfold jointMass
  rw [← Fintype.prod_sum (κ := fun _ : E ↦ Bool)
    (fun e ↦ joint (J e) (decide (e ∈ I)) (p e) (r e))]
  simp only [sum_joint, prod_mul_distrib]
  simp [mass, mask]

theorem sum_sector (G : Network V E) (J : E → ℝ) (I : Finset E)
    (a c : (V → Bit) → Bit) :
    ∑ b, sector G J I a c b = Z G (mask I J) a * Z G J c := by
  unfold sector Z
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hp : flux G p = a <;> by_cases hr : flux G r = c <;>
    simp [hp, hr, sum_jointMass]

end StatMech.RandomCurrent
