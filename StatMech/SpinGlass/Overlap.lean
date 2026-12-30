module

public import StatMech.Finite.Probability
public import StatMech.Ising.StiffColumns.Defs
public import Mathlib.Algebra.BigOperators.Field

/-!
# Two independent replicas in finite volume

Fix the couplings before taking either expectation. Both replicas use the same normalized
weight. Averaging the resulting identity over disorder therefore puts the square inside
the disorder average.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.SpinGlass

variable {V : Type*} [Fintype V] [DecidableEq V] (μ : Weight (V → Bool))

/-- The site overlap of two Ising configurations, averaged over all sites. -/
def siteOverlap (σ τ : V → Bool) : ℝ :=
  (∑ i, Tilt.sign (σ i) * Tilt.sign (τ i)) / Fintype.card V

/-- At fixed disorder the overlap correlation is the square of the spin correlation. -/
theorem overlap_pair (i j : V) :
    (μ.expect fun σ ↦ μ.expect fun τ ↦
      (Tilt.sign (σ i) * Tilt.sign (τ i)) * (Tilt.sign (σ j) * Tilt.sign (τ j))) =
    (μ.expect fun σ ↦ Tilt.sign (σ i) * Tilt.sign (σ j)) ^ 2 := by
  let f := fun σ : V → Bool ↦ Tilt.sign (σ i) * Tilt.sign (σ j)
  have h (σ : V → Bool) :
      (μ.expect fun τ ↦
        (Tilt.sign (σ i) * Tilt.sign (τ i)) * (Tilt.sign (σ j) * Tilt.sign (τ j))) =
        μ.expect f * f σ := by
    simp_rw [mul_mul_mul_comm (Tilt.sign (σ i)) _ (Tilt.sign (σ j))]
    rw [mul_comm (μ.expect f)]
    exact μ.expect_smul (f σ) f
  simp_rw [h]
  rw [sq]
  exact μ.expect_smul (μ.expect f) f

/-- The event that the two site overlaps disagree, expressed using the original spins. -/
theorem overlap_disagreement (i j : V) :
    (μ.expect fun σ ↦ μ.expect fun τ ↦
      if (σ i ^^ τ i) = (σ j ^^ τ j) then (0 : ℝ) else 1) =
    (1 - (μ.expect fun σ ↦ Tilt.sign (σ i) * Tilt.sign (σ j)) ^ 2) / 2 := by
  rw [← overlap_pair]
  have h (x y : Bool) :
      (if x = y then (0 : ℝ) else 1) = (1 - Tilt.sign x * Tilt.sign y) / 2 := by
    cases x <;> cases y <;> norm_num [Tilt.sign]
  have lin (f : (V → Bool) → ℝ) :
      (μ.expect fun σ ↦ (1 - f σ) / 2) = (1 - μ.expect f) / 2 := by
    simp only [Weight.expect_prob, ← mul_div_assoc, mul_sub, mul_one, ← sum_div,
      sum_sub_distrib, μ.sum_prob]
  simp_rw [h, Tilt.sign_xor, lin]

private theorem expect_sum {Ω I : Type*} [Fintype Ω] [Fintype I] (w : Weight Ω) (f : I → Ω → ℝ) :
    (w.expect fun σ ↦ ∑ i, f i σ) = ∑ i, w.expect (f i) := by
  simp only [Weight.expect_prob, mul_sum]
  exact sum_comm

private theorem expect_mul {Ω : Type*} [Fintype Ω] (w : Weight Ω) (a : ℝ) (f : Ω → ℝ) :
    (w.expect fun σ ↦ a * f σ) = a * w.expect f := w.expect_smul a f

/-- Mean squared overlap equals the mean squared correlation over ordered pairs, diagonal
included. No independence among the sites of a single configuration is required. -/
theorem expect_siteOverlap_sq :
    (μ.expect fun σ ↦ μ.expect fun τ ↦ siteOverlap σ τ ^ 2) =
    ((Fintype.card V : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, (μ.expect fun σ ↦ Tilt.sign (σ i) * Tilt.sign (σ j)) ^ 2 := by
  have expand (σ τ : V → Bool) :
      siteOverlap σ τ ^ 2 = ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        ∑ i, ∑ j, (Tilt.sign (σ i) * Tilt.sign (τ i)) * (Tilt.sign (σ j) * Tilt.sign (τ j)) := by
    rw [siteOverlap, div_pow, div_eq_inv_mul, sq (∑ _, _)]
    rw [sum_mul]
    simp only [mul_sum]
  simp_rw [expand, expect_mul, expect_sum, overlap_pair]

end StatMech.SpinGlass

namespace StatMech.StiffColumns

/-- The correlation sum in the strip estimates is the thermal second moment of the actual
two-replica overlap for the same couplings, with either boundary convention. -/
theorem overlapSq_eq_replicas {N m : ℕ} (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) :
    overlapSq β closed V H =
      let μ := Weight.gibbs β (score closed V H)
      μ.expect fun σ ↦ μ.expect fun τ ↦ SpinGlass.siteOverlap σ τ ^ 2 := by
  simp only [SpinGlass.expect_siteOverlap_sq, overlapSq, corr, Site, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]

end StatMech.StiffColumns
