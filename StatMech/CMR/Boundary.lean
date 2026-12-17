module

public import StatMech.CMR.Blue

/-! Closing every blue edge of a cut leaves an exterior weight determined by the
common overlap of the interior endpoints. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

variable {E Ω : Type*} [Fintype E]

/-- Exterior weights with all cut edges nonblue, given the two interior spin assignments. -/
def closedPair (k : E → ℝ) (η : E → Bool) (w : Ω → ℝ) (x : E → Ω → Bool)
    (i j : E → Bool) (σ τ : Ω) : ℝ :=
  w σ * w τ * ∏ e,
    (edgeWeight (k e) (η e) (i e ^^ x e σ) * edgeWeight (k e) (η e) (j e ^^ x e τ) *
      (1 - blue (k e) (η e) (i e ^^ x e σ) (j e ^^ x e τ)))

/-- A constant interior overlap removes the dependence on the signs of the cut couplings. -/
theorem closedPair_eq (k : E → ℝ) (η : E → Bool) (w : Ω → ℝ) (x : E → Ω → Bool)
    (i j : E → Bool) (σ τ : Ω) (b : Bool) (hp : ∀ e, (i e ^^ j e) = b) :
    closedPair k η w x i j σ τ =
      scale k * cutWeight (activity k) w (fun e a ↦ spin (x e a)) b σ τ := by
  have h (e : E) : spin ((i e ^^ x e σ) ^^ (j e ^^ x e τ)) * tanh (k e) =
      spin b * activity k e * spin (x e σ) * spin (x e τ) := by
    rw [← hp e]
    simp only [spin, Tilt.sign_xor, activity]
    ac_rfl
  simp only [closedPair, closed_edge, h, prod_mul_distrib, cutWeight, scale, prefactor,
    ← sum_neg_distrib, exp_sum]
  ac_rfl

theorem scale_pos (k : E → ℝ) : 0 < scale k :=
  mul_pos (exp_pos _) (prod_pos fun _ _ ↦ cosh_pos _)

/-- Nonnegative activities suffice because each exterior moment enters as a square. -/
theorem oddSum_nonneg [Fintype Ω] (k : E → ℝ) (w : Ω → ℝ) (X : E → Ω → ℝ) (Y : Ω → ℝ)
    (hk : ∀ e, 0 ≤ k e) : 0 ≤ oddSum (activity k) w X Y := by
  have ha (e : E) : 0 ≤ activity k e := by
    rw [activity, tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self (hk e))))
      (add_pos (exp_pos _) (exp_pos _)).le
  refine sum_nonneg fun _ _ ↦ ?_
  split
  · exact mul_nonneg (prod_nonneg fun e _ ↦ ha e) (sq_nonneg _)
  · exact le_rfl

end StatMech.CMR
