module

public import StatMech.Ising.Density
public import StatMech.Ising.Order
public import StatMech.Ising.Tests

/-! The two comparisons for binary Ising disorder. Tests are restricted
to simultaneous satisfaction and joint exponentials with nonnegative coefficients. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

theorem Comparison.normalize {n A B c : ℝ} {p : Prop}
    (h : Comparison n p A B) (hB : 0 < B) (hc : 0 < c) :
    Comparison n p (c * A / B) c where
  lower hn := (div_le_iff₀ hB).mpr (mul_le_mul_of_nonneg_left (h.lower hn) hc.le)
  upper hn := (le_div_iff₀ hB).mpr (mul_le_mul_of_nonneg_left (h.upper hn) hc.le)
  one hn := (div_eq_iff hB.ne').mpr (congrArg (c * ·) (h.one hn))
  strict_lower hn := by rw [div_lt_iff₀ hB, mul_lt_mul_iff_right₀ hc, h.strict_lower hn]
  strict_upper hn := by rw [lt_div_iff₀ hB, mul_lt_mul_iff_right₀ hc, h.strict_upper hn]

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {β : ℝ} {a : E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem bias_pos (hβ : 0 < β) (ha : ∀ e, 0 < a e) (e : E) : 0 < bias β a e := by
  simpa only [tanh_zero, bias] using tanh_strict (mul_pos hβ (ha e))

/-- Comparison for any test that realizes an increase of the product biases. -/
theorem product_comparison (hβ : 0 < β) (ha : ∀ e, 0 < a e) (n : ℝ)
    {v : E → ℝ} (htv : bias β a ≤ v) (hv : ∀ e, v e ≤ 1) {c : ℝ} (hc : 0 < c)
    {f : (E → Bool) → ℝ}
    (h : ∀ y : E → Bool, (∏ e, coin (bias β a e) (y e)) * f y = c * ∏ e, coin (v e) (y e)) :
    Comparison n (changesCycle G (bias β a) v) (tilted G β a n f) c := by
  rw [tilted_eq G β a v n c f h]
  have hd : 0 < ∑ J, likelihood G (bias β a) J ^ n :=
    sum_pos (fun J _ => rpow_pos_of_pos (bias_likelihood_pos G β a J) _) univ_nonempty
  exact (sum_order G (bias_pos hβ ha) (fun _ => tanh_lt_one _) htv hv n).normalize hd hc

/-- Theorem 1 of *Exponential and extremal Nishimori comparisons for binary
Ising disorder* (doi:10.5281/zenodo.25042583). In each Comparison the lower
range is [0,1], the reverse range is [1,2] and every positive integer. At one
there is equality. Elsewhere in these ranges strictness is equivalent to the
displayed nonbridge condition. -/
theorem nishimori_comparisons (hβ : 0 < β) (ha : ∀ e, 0 < a e)
    (n : ℝ) (F : Finset E) (s : E → ℝ) (hs : ∀ e ∈ F, 0 ≤ s e) :
    Comparison n (∃ e ∈ F, nonbridge G e)
      (tilted G β a n (allSatisfied F)) (∏ e ∈ F, (1 + tanh (β * a e)) / 2) ∧
    Comparison n (∃ e ∈ F, 0 < s e ∧ nonbridge G e)
      (tilted G β a n (exponential F s))
      (∏ e ∈ F, cosh (β * a e + s e) / cosh (β * a e)) := by
  have ht (e : E) : bias β a e < 1 := tanh_lt_one _
  constructor
  · have hforce : bias β a ≤ force F (bias β a) := by
      intro e
      simp only [force]
      split
      · exact (ht e).le
      · exact le_rfl
    have hu (e : E) : force F (bias β a) e ≤ 1 := by
      unfold force
      split
      · exact le_rfl
      · exact (ht e).le
    have he : changesCycle G (bias β a) (force F (bias β a)) ↔ ∃ e ∈ F, nonbridge G e := by
      apply exists_congr
      intro e
      by_cases he : e ∈ F <;> simp [force, he, ht e]
    rw [← he]
    apply product_comparison G hβ ha n hforce hu _ (force_identity F (bias β a))
    exact prod_pos (fun e _ => div_pos (add_pos zero_lt_one (bias_pos hβ ha e)) (by norm_num))
  · have hshift : bias β a ≤ shift F β a s := by
      intro e
      by_cases he : e ∈ F
      · simp only [shift, he, ite_true, bias]
        exact tanh_strict.monotone (le_add_of_nonneg_right (hs e he))
      · simp [shift, he]
    have hu (e : E) : shift F β a s e ≤ 1 := by
      unfold shift
      split
      · exact (tanh_lt_one _).le
      · exact (ht e).le
    have he : changesCycle G (bias β a) (shift F β a s) ↔
        ∃ e ∈ F, 0 < s e ∧ nonbridge G e := by
      apply exists_congr
      intro e
      by_cases he : e ∈ F
      · simp only [shift, he, ite_true, bias, tanh_strict.lt_iff_lt, lt_add_iff_pos_right, true_and]
      · simp [shift, he]
    rw [← he]
    exact product_comparison G hβ ha n hshift hu
      (prod_pos fun _ _ => div_pos (cosh_pos _) (cosh_pos _)) (shift_identity F β a s)

end StatMech.Tilt
