module

public import StatMech.FK.Tiles.Occupation

/-!
# Testing occupation odds on an exterior fibre

The idea of summing a cross-ratio inequality comes from Chang, Liu, Ma and Xu's
three-dimensional Ising CFT work (`UniqueCFT.Analysis.OddsDensity`, revision 556d506).
Here each pattern has many possible extensions to all bonds. Summing only over subsets
of the support counts each configuration once. No division by a fibre mass is needed.
-/

@[expose] public section
noncomputable section
open Finset
namespace StatMech.Tiles.Occupation

variable {E : Type} [Fintype E] [DecidableEq E]
variable {w : Finset E → ℝ} {I O : Finset E} {C : ℝ}

omit [Fintype E] in
private theorem sum_patterns (s : Finset (Finset E)) (I : Finset E) (g : Finset E → ℝ) :
    (∑ a ∈ I.powerset, ∑ A ∈ s with A ∩ I = a ∩ I, g A) = ∑ A ∈ s, g A := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := fun A ↦ A ∩ I) (t := I.powerset)
    (fun _ _ ↦ mem_powerset.mpr inter_subset_right) g)
  refine sum_congr rfl fun a ha ↦ ?_
  rw [inter_eq_left.mpr (mem_powerset.mp ha)]

private theorem sum_column (w : Finset E → ℝ) (I O b : Finset E) {f : Finset E → ℝ}
    (locality : ∀ A B : Finset E, A ∩ I = B ∩ I → f A = f B) :
    (∑ A with A ∩ O = b ∩ O, w A * f A) = ∑ a ∈ I.powerset, table w I O a b * f a := by
  rw [← sum_patterns _ I]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [filter_comm, filter_filter, table, sum_mul]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [locality A a (mem_filter.mp hA).2.1]

private theorem column_odds (odds : Odds (table w I O) C) {f : Finset E → ℝ}
    (hf : ∀ A, 0 ≤ f A) (locality : ∀ A B : Finset E, A ∩ I = B ∩ I → f A = f B)
    (b v : Finset E) :
    (∑ A with A ∩ O = b ∩ O, w A * f A) * (∑ A with A ∩ O = v ∩ O, w A) ≤
      C * ((∑ A with A ∩ O = v ∩ O, w A * f A) * (∑ A with A ∩ O = b ∩ O, w A)) := by
  have plain (x : Finset E) :
      (∑ A with A ∩ O = x ∩ O, w A) = ∑ a ∈ I.powerset, table w I O a x := by
    simpa only [mul_one] using sum_column w I O x (f := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  rw [sum_column w I O b locality, sum_column w I O v locality, plain b, plain v,
    sum_mul, sum_mul, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right (odds a b u v) (hf a)

/-- On each exterior fibre a nonnegative local test has conditional mean at most
`C` times its full mean, with both masses cleared. Nonnegativity of the weights
is needed only for the probability interpretation of the two comparisons. -/
theorem fiber_upper (hw : ∀ A, 0 ≤ w A) (odds : Odds (table w I O) C) {f : Finset E → ℝ}
    (hf : ∀ A, 0 ≤ f A) (locality : ∀ A B : Finset E, A ∩ I = B ∩ I → f A = f B)
    (b : Finset E) :
    (∑ A with A ∩ O = b ∩ O, w A * f A) * (∑ A, w A) ≤
      C * (∑ A, w A * f A) * (∑ A with A ∩ O = b ∩ O, w A) := by
  have _ := hw
  rw [← sum_patterns univ O w, ← sum_patterns univ O (fun A ↦ w A * f A),
    mul_sum, mul_sum _ _ C, sum_mul]
  refine sum_le_sum fun v _ ↦ ?_
  simpa only [mul_assoc] using column_odds odds hf locality b v

/-- The reverse comparison with the same constant, obtained by exchanging columns. -/
theorem fiber_lower (hw : ∀ A, 0 ≤ w A) (odds : Odds (table w I O) C) {f : Finset E → ℝ}
    (hf : ∀ A, 0 ≤ f A) (locality : ∀ A B : Finset E, A ∩ I = B ∩ I → f A = f B)
    (b : Finset E) :
    (∑ A, w A * f A) * (∑ A with A ∩ O = b ∩ O, w A) ≤
      C * (∑ A with A ∩ O = b ∩ O, w A * f A) * (∑ A, w A) := by
  have _ := hw
  rw [← sum_patterns univ O w, ← sum_patterns univ O (fun A ↦ w A * f A), sum_mul, mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  simpa only [mul_assoc] using column_odds odds hf locality v b

end StatMech.Tiles.Occupation
