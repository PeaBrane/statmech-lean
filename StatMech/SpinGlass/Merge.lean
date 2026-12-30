module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cancellation when merging blocks of equal weight

A negative product between two block overlaps measures how much cancellation is possible.
The blocks may be dependent. The expectations below can include the disorder, the layout
and both replicas in a single probability law.
-/
@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace StatMech.SpinGlass

variable {I : Type*} [Fintype I]

/-- Mean absolute child overlap minus the absolute value of the mean child overlap. -/
def mergeLoss (x : I → ℝ) : ℝ :=
  ((∑ i, |x i|) - |∑ i, x i|) / Fintype.card I

/-- The sum over ordered pairs counts each opposite-sign pair twice. The diagonal vanishes. -/
theorem mergeLoss_sq_le (x : I → ℝ) :
    mergeLoss x ^ 2 ≤
      (2 * ∑ i, ∑ j, max (-(x i * x j)) 0) / (Fintype.card I : ℝ) ^ 2 := by
  rw [mergeLoss, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ (∑ i, |x i|) ^ 2 - |∑ i, x i| ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (∑ i, x i))
        (sub_nonneg.mpr (abs_sum_le_sum_abs x univ))]
    _ = 2 * ∑ i, ∑ j, max (-(x i * x j)) 0 := by
      rw [sq_abs, sq, sq, sum_mul, sum_mul]
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [← abs_mul]
      rcases le_total 0 (x i * x j) with h | h
      · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
        ring
      · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem sq_integral_le_of_sq_le {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) (h : ∀ ω, f ω ^ 2 ≤ g ω) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, g ω ∂P := by
  let a := ∫ ω, f ω ∂P
  have hlin : (∫ ω, 2 * a * f ω ∂P) ≤ ∫ ω, g ω + a ^ 2 ∂P :=
    integral_mono (hf.const_mul _) (hg.add (integrable_const _)) fun ω ↦ by
      dsimp
      nlinarith [sq_nonneg (f ω - a), h ω]
  rw [integral_const_mul, integral_add hg (integrable_const _), integral_const] at hlin
  simp only [probReal_univ, one_smul] at hlin
  change a ^ 2 ≤ _
  change 2 * a * a ≤ _ at hlin
  nlinarith

/-- A common upper bound on the mean negative product of distinct children controls the
expected loss at one merge. No conditioning on the signs of the other children is needed. -/
theorem integral_mergeLoss_le [Nonempty I] {x : Ω → I → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, Integrable (fun ω ↦ x ω i) P)
    (hint : ∀ i j, Integrable (fun ω ↦ max (-(x ω i * x ω j)) 0) P)
    (hpair : ∀ i j, i ≠ j → (∫ ω, max (-(x ω i * x ω j)) 0 ∂P) ≤ b) :
    (∫ ω, mergeLoss (x ω) ∂P) ≤ Real.sqrt (2 * b) := by
  have hl : Integrable (fun ω ↦ mergeLoss (x ω)) P :=
    ((integrable_finsetSum _ fun i _ ↦ (hx i).abs).sub
      (integrable_finsetSum _ fun i _ ↦ hx i).abs).div_const _
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let g (ω : Ω) := ∑ i, ∑ j, max (-(x ω i * x ω j)) 0
  have hg : Integrable g P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  have hmean : (∫ ω, g ω ∂P) ≤ n ^ 2 * b := by
    unfold g
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, b := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
        refine sum_le_sum fun j _ ↦ ?_
        by_cases h : i = j
        · subst j
          have hz (ω : Ω) : max (-(x ω i * x ω i)) 0 = 0 :=
            max_eq_right (neg_nonpos.mpr (mul_self_nonneg _))
          simpa only [hz, integral_zero] using hb
        · exact hpair i j h
      _ = n ^ 2 * b := by simp [n, nsmul_eq_mul, sq, mul_assoc]
  apply Real.le_sqrt_of_sq_le
  refine (sq_integral_le_of_sq_le hl ((hg.const_mul 2).div_const (n ^ 2))
    (fun ω ↦ mergeLoss_sq_le (x ω))).trans ?_
  rw [integral_div, integral_const_mul, div_le_iff₀ (sq_pos_of_pos hn)]
  nlinarith

end StatMech.SpinGlass
