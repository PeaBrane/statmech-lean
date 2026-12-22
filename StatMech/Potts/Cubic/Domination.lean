module

public import StatMech.Potts.Cubic.Domination.Gaussian
public import StatMech.RandomCurrent.TorusVariance
import Mathlib.Algebra.BigOperators.Field

/-!
# Exponential and second moments of the first color on the periodic cube

Gaussian domination with a linear displacement field bounds the exponential moment of every
test function in the range of `1 - avg`. For Potts colors, placed at orthogonal unit vectors,
the displacement points from the mean of the colors towards the first one. The squared
length `1 - 1 / q` of that direction is the constant in both bounds.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic

variable {d N : ℕ} [NeZero N]

namespace Domination

/-- Summation by parts. Each edge appears once, so there is no factor of two. -/
theorem sum_edges_mul (hd : 0 < d) (f g : Torus d N → ℝ) :
    ∑ e : Fin d × Torus d N, (f e.2 - f (tail e)) * (g e.2 - g (tail e)) =
      2 * d * dot f (g - avg g) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hx (x : Torus d N) : 2 * d * (f x * (g x - avg g x)) =
      ∑ i : Fin d, f x * (2 * g x - g (x + shift N i) - g (x - shift N i)) := by
    have hc : ∑ _i : Fin d, 2 * g x = 2 * d * g x := by simp; ring
    rw [← mul_sum]
    simp only [sub_sub, sum_sub_distrib, hc, avg]
    field_simp
  simp only [dot, mul_sum, Pi.sub_apply, hx, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := Equiv.sum_comp (Equiv.addRight (shift N i)) fun x ↦ f x * (g (x - shift N i) - g x)
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  simp only [tail, sub_mul, sum_sub_distrib]
  rw [h, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem sum_sub_avg (hd : 0 < d) (g : Torus d N → ℝ) : ∑ x, (g - avg g) x = 0 := by
  have h := sum_edges_mul hd (fun _ ↦ 1) g
  simp only [sub_self, zero_mul, sum_const_zero, dot, one_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

variable {C I : Type*} [Fintype C] [Fintype I]

/-- The displaced energy, with the linear term summed by parts. -/
theorem energy_sub (hd : 0 < d) (v u : Torus d N → I → ℝ) :
    energy (fun x ↦ v x - u x) = energy v -
      2 * (2 * d * ∑ i, dot (fun x ↦ v x i) ((fun x ↦ u x i) - avg fun x ↦ u x i)) +
      2 * d * ∑ i, dot (fun x ↦ u x i) ((fun x ↦ u x i) - avg fun x ↦ u x i) := by
  simp only [mul_sum _ _ (2 * (d : ℝ)), ← sum_edges_mul hd]
  rw [sum_comm, sum_comm (t := univ (α := Fin d × Torus d N)), mul_sum, energy, energy,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [gap, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.sub_apply]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Gaussian domination as an exponential moment bound for the Gibbs weight of colors placed
at arbitrary points, tested against any field in the range of `1 - avg`. -/
theorem sum_exp_le (hN : Even N) (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (s : C → I → ℝ)
    (u : Torus d N → I → ℝ) :
    ∑ σ : Torus d N → C, Real.exp (2 * d * β *
        ∑ i, dot (fun x ↦ s (σ x) i) ((fun x ↦ u x i) - avg fun x ↦ u x i)) *
        Real.exp (-(β / 2) * energy fun x ↦ s (σ x)) ≤
      Real.exp (d * β * ∑ i, dot (fun x ↦ u x i) ((fun x ↦ u x i) - avg fun x ↦ u x i)) *
        ∑ σ : Torus d N → C, Real.exp (-(β / 2) * energy fun x ↦ s (σ x)) := by
  have h := shifted_le s hN hβ u
  simp only [shifted, energy_sub hd, Pi.zero_apply, sub_zero] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Domination

open Domination

variable {q : ℕ} [NeZero q] {β : ℝ}

/-- Colors at orthogonal unit vectors. -/
private def unit (c i : Fin q) : ℝ := if i = c then 1 else 0

omit [NeZero q] in
private theorem gap_unit (a b : Fin q) : gap (unit a) (unit b) = if a = b then 0 else 2 := by
  have h (i : Fin q) : (unit a i - unit b i) ^ 2 =
      unit a i + unit b i - 2 * (unit a i * if i = b then 1 else 0) := by
    unfold unit
    split_ifs <;> norm_num
  simp only [gap, h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  by_cases hab : a = b
  · simp [unit, hab]
    norm_num
  · simp [unit, hab, Ne.symm hab]
    norm_num

private theorem mass_eq (hβ : 0 ≤ β) (σ : Torus d N → Fin q) :
    (torusSpin d N q β).mass σ = Real.exp (β * Fintype.card (Fin d × Torus d N)) *
      Real.exp (-(β / 2) * energy fun x ↦ unit (σ x)) := by
  have hc : β * Fintype.card (Fin d × Torus d N) = ∑ _e : Fin d × Torus d N, β := by
    simp [mul_comm]
  rw [hc, ← Real.exp_add, energy, mul_sum, ← sum_add_distrib, Real.exp_sum]
  change ∏ e, _ = _
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases h : σ e.2 = σ (tail e)
  · have h' : σ ((torusNet d N).src e) = σ ((torusNet d N).dst e) := h
    simp [gap_unit, h, h', act_of_nonneg hβ]
  · have h' : ¬σ ((torusNet d N).src e) = σ ((torusNet d N).dst e) := h
    simp [gap_unit, h, h']

/-- The direction from the mean of the colors to the first color. -/
private def pull (q : ℕ) [NeZero q] (i : Fin q) : ℝ := (if i = 0 then 1 else 0) - 1 / q

private theorem unit_pull (c : Fin q) :
    ∑ i, unit c i * pull q i = (if c = 0 then 1 else 0) - 1 / q := by
  simp [unit, pull]

private theorem pull_sq : ∑ i, pull q i * pull q i = 1 - 1 / q := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h (i : Fin q) : pull q i * pull q i = unit 0 i * pull q i - 1 / q * pull q i := by
    simp only [pull, unit]
    ring
  have h0 : ∑ i, pull q i = 0 := by simp [pull, hq]
  simp only [h, sum_sub_distrib, ← mul_sum, h0, unit_pull]
  simp

omit [NeZero N] in
private theorem avg_mul (c : ℝ) (u : Torus d N → ℝ) :
    (avg fun x ↦ u x * c) = fun x ↦ avg u x * c := by
  funext x
  simp only [avg, ← add_mul, ← sum_mul, mul_assoc]

private theorem dot_mul (a b : ℝ) (f u : Torus d N → ℝ) :
    dot (fun x ↦ f x * a) ((fun x ↦ u x * b) - avg fun x ↦ u x * b) =
      dot f (u - avg u) * (a * b) := by
  simp only [avg_mul, dot, sum_mul, Pi.sub_apply]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem pairing_eq (hd : 0 < d) (u : Torus d N → ℝ) (c : ℝ) (σ : Torus d N → Fin q) :
    ∑ i, dot (fun x ↦ unit (σ x) i)
        ((fun x ↦ u x * (c * pull q i)) - avg fun x ↦ u x * (c * pull q i)) =
      c * dot (u - avg u) (first σ) := by
  have h (i : Fin q) : dot (fun x ↦ unit (σ x) i)
      ((fun x ↦ u x * (c * pull q i)) - avg fun x ↦ u x * (c * pull q i)) =
      ∑ x, c * ((u - avg u) x * (unit (σ x) i * pull q i)) := by
    simp only [avg_mul, dot, Pi.sub_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [h]
  rw [sum_comm]
  simp only [← mul_sum, unit_pull, mul_sub, sum_sub_distrib, ← sum_mul, sum_sub_avg hd, zero_mul,
    mul_zero, sub_zero]
  rfl

set_option linter.unusedVariables false in
/-- **Gaussian domination** for the first color: the exponential moment of a test function
`u - avg u` is at most that of a Gaussian field with the same Dirichlet form. -/
theorem expect_exp_drop (hN : Even N) (h4 : 4 ≤ N) (hd : 0 < d) (hβ : 0 < β) (u : Torus d N → ℝ) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (dot (u - avg u) (first σ))) ≤
      Real.exp ((1 - 1 / q) * dot u (u - avg u) / (2 * (2 * d * β))) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  let c := (2 * d * β)⁻¹
  have h := sum_exp_le hN hd hβ.le (unit (q := q)) fun x i ↦ u x * (c * pull q i)
  have hsq : ∑ i, dot (fun x ↦ u x * (c * pull q i))
      ((fun x ↦ u x * (c * pull q i)) - avg fun x ↦ u x * (c * pull q i)) =
      dot u (u - avg u) * (c ^ 2 * (1 - 1 / q)) := by
    simp only [dot_mul, ← pull_sq, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hlin (y : ℝ) : 2 * d * β * (c * y) = y := by
    unfold c
    field_simp
  have hquad : d * β * (dot u (u - avg u) * (c ^ 2 * (1 - 1 / q))) =
      (1 - 1 / q) * dot u (u - avg u) / (2 * (2 * d * β)) := by
    unfold c
    field_simp
  simp only [pairing_eq hd, hsq, hlin, hquad] at h
  rw [Weight.expect, smul_eq_mul, inv_mul_le_iff₀ (Weight.total_pos _), Weight.total, mul_comm]
  simp only [smul_eq_mul, mass_eq hβ.le, ← mul_sum]
  rw [mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The second moment of a test function `u - avg u` of the first color is at most its
Dirichlet form divided by the total coupling `2 * d * β` at a site. -/
theorem expect_sq_drop (hN : Even N) (h4 : 4 ≤ N) (hd : 0 < d) (hβ : 0 < β) (u : Torus d N → ℝ) :
    (torusSpin d N q β).expect (fun σ ↦ dot (u - avg u) (first σ) ^ 2) ≤
      (1 - 1 / q) * dot u (u - avg u) / (2 * d * β) := by
  let w := torusSpin d N q β
  let K := (1 - 1 / q) * dot u (u - avg u) / (2 * d * β)
  have hlin (t : ℝ) (σ : Torus d N → Fin q) :
      dot ((fun x ↦ u x * t) - avg fun x ↦ u x * t) (first σ) =
        t * dot (u - avg u) (first σ) := by
    simp only [avg_mul, dot, mul_sum, Pi.sub_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  have htilt (t : ℝ) : ∑ σ, Real.exp (t * dot (u - avg u) (first σ) - t ^ 2 * K / 2) *
      w.mass σ ≤ ∑ σ, w.mass σ := by
    have h := expect_exp_drop (q := q) hN h4 hd hβ fun x ↦ u x * t
    simp only [hlin, dot_mul] at h
    rw [Weight.expect, smul_eq_mul, inv_mul_le_iff₀ (Weight.total_pos _), Weight.total,
      mul_comm] at h
    simp only [Real.exp_sub, div_mul_eq_mul_div, ← sum_div]
    rw [div_le_iff₀ (Real.exp_pos _)]
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [mul_comm]
      congr 2
      unfold K
      ring
  have h := RandomCurrent.Torus.secondMoment_le_of_tilt w.mass
    (fun σ ↦ dot (u - avg u) (first σ)) w.nonneg K htilt
  rw [Weight.expect, smul_eq_mul, inv_mul_le_iff₀ (Weight.total_pos _), Weight.total, mul_comm]
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end StatMech.Cubic
