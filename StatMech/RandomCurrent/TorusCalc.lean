module

public import StatMech.RandomCurrent.Torus
import Mathlib.Tactic.Ring

/-! Summation by parts on the periodic cube and positivity of its spin correlation form.
The graph has one edge per site in each positive direction, so the Laplacian uses both
orientations and there is no factor of two in the energy identity. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N]

@[simp] theorem nextV_prevV (i : Fin 3) (x : Vertex N) : nextV i (prevV i x) = x := by
  simp [nextV, prevV]

@[simp] theorem prevV_nextV (i : Fin 3) (x : Vertex N) : prevV i (nextV i x) = x := by
  simp [nextV, prevV]

def nextVEquiv (i : Fin 3) : Vertex N ≃ Vertex N where
  toFun := nextV i
  invFun := prevV i
  left_inv := prevV_nextV i
  right_inv := nextV_prevV i

theorem summation_by_parts (f g : Vertex N → ℝ) :
    ∑ e : Edge N, (f e.2 - f (nextV e.1 e.2)) * (g e.2 - g (nextV e.1 e.2)) =
      ∑ x, f x * lap g x := by
  simp only [lap, mul_sum, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := (nextVEquiv i).sum_comp (fun x => f x * (g (prevV i x) - g x))
  simp only [nextVEquiv, Equiv.coe_fn_mk, prevV_nextV] at h
  simp only [sub_mul, sum_sub_distrib]
  rw [h, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem edgeEnergy_eq (f : Vertex N → ℝ) : edgeEnergy f = ∑ x, f x * lap f x := by
  simpa only [edgeEnergy, sq] using summation_by_parts f f

theorem sum_lap (f : Vertex N → ℝ) : ∑ x, lap f x = 0 := by
  simpa using (summation_by_parts (fun _ => 1) f).symm

/-- The correlation form is the second moment of a linear combination of the spins. -/
theorem form_eq_spin (β : ℝ) (f : Vertex N → ℝ) :
    form β f =
      (∑ σ, (∑ x, spin (σ x) * f x)^2 * spinWeight (net N) (coupling N β) σ) /
      ∑ σ, spinWeight (net N) (coupling N β) σ := by
  let w := spinWeight (net N) (coupling N β)
  let L (σ : Vertex N → Bit) (x : Vertex N) := spin (σ x) * f x
  have hw := spinPartition_pos (net N) (coupling N β)
  have hxy (x y : Vertex N) :
      f x * f y * two β x y * (∑ σ, w σ) = ∑ σ, L σ x * L σ y * w σ := by
    rw [mul_assoc, two, corr_pair_eq_spin, div_mul_cancel₀ _ hw.ne', mul_sum]
    exact sum_congr rfl fun σ _ => by dsimp only [L, w]; ring
  rw [eq_div_iff hw.ne']
  change (∑ x, ∑ y, f x * f y * two β x y) * (∑ σ, w σ) =
    ∑ σ, (∑ x, L σ x)^2 * w σ
  simp only [sum_mul, hxy]
  simp only [sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (L _ _) (L _ _)]

theorem form_nonneg (β : ℝ) (f : Vertex N → ℝ) : 0 ≤ form β f := by
  rw [form_eq_spin]
  exact div_nonneg (sum_nonneg fun σ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (spinPartition_pos _ _).le

theorem form_add_le (β : ℝ) (f g : Vertex N → ℝ) :
    form β (f + g) ≤ 2 * form β f + 2 * form β g := by
  refine (le_add_of_nonneg_right (form_nonneg β (f - g))).trans_eq ?_
  simp only [form, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end StatMech.RandomCurrent.Torus
