module

public import StatMech.Ising.StiffColumns.Defs

/-! The correlation of two sites joined by one bond. -/
@[expose] public section
noncomputable section
open Real Finset
namespace StatMech.StiffColumns

/-- A configuration on two columns with one site each is a pair of signs. -/
private def twoSites : (Site 2 1 → Bool) ≃ Bool × Bool where
  toFun σ := (σ (0, 0), σ (1, 0))
  invFun p x := if x.1 = 0 then p.1 else p.2
  left_inv σ := by
    funext ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> simp
  right_inv p := by simp

/-- Sanity check: two sites joined by one bond `h` have correlation `tanh (β h)`. -/
theorem corr_two_sites (β h : ℝ) (V : Fin 2 → Fin 1 → ℝ) :
    corr β false V (fun _ _ ↦ h) (0, 0) (1, 0) = tanh (β * h) := by
  have hs (σ : Site 2 1 → Bool) : score false V (fun _ _ ↦ h) σ =
      h * (Tilt.sign (σ (0, 0)) * Tilt.sign (σ (1, 0))) := by
    simp [score, bonds]
  have hr (f : Bool → Bool → ℝ) : ∑ σ : Site 2 1 → Bool, f (σ (0, 0)) (σ (1, 0)) =
      f true true + f true false + (f false true + f false false) := by
    rw [← twoSites.symm.sum_comp, Fintype.sum_prod_type]
    simp [twoSites]
  have hp := exp_pos (β * h)
  have hn := exp_pos (-(β * h))
  simp only [corr, Weight.expect, Weight.total, Weight.gibbs, hs, smul_eq_mul]
  rw [hr fun p q ↦ exp (β * (h * (Tilt.sign p * Tilt.sign q))),
    hr fun p q ↦ exp (β * (h * (Tilt.sign p * Tilt.sign q))) * (Tilt.sign p * Tilt.sign q)]
  simp only [Tilt.sign, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_neg, mul_one, neg_neg]
  field_simp
  ring

end StatMech.StiffColumns
