module

public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# Deficit at the stopping scale

The terminal estimate in the proof of Theorem 1 of Pei, *Power-law spin-glass order on
positive-density sets without moment assumptions*. Cauchy–Schwarz uses only the number of
blocks and their total mass. A small terminal root retains the finite-size term.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {g H K : ℝ}

private theorem sum_sqrt_mass {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    {P : Blocks V} {d t : ℝ} (h : Frame P d H t) (hH : 0 ≤ H) :
    ∑ A ∈ P, √(mass A) ≤ pop V * √H * exp (-(t / 2)) := by
  have hn : 0 ≤ pop V := by unfold pop; positivity
  have hmass : ∑ A ∈ P, mass A = pop V := by
    have hcard := card_biUnion h.separate
    rw [h.full, card_univ] at hcard
    unfold mass pop
    exact_mod_cast hcard.symm
  calc
    _ ≤ √(pop V) * √(P.card : ℝ) := by
      simpa only [sqrt_one, mul_one, hmass, sum_const, nsmul_eq_mul] using
        Real.sum_sqrt_mul_sqrt_le (f := mass) (g := fun _ ↦ 1) P
          (fun A ↦ by unfold mass; positivity) (fun _ ↦ zero_le_one)
    _ ≤ √(pop V) * √(H * pop V / exp t) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt h.count) (sqrt_nonneg _)
    _ = √(pop V) * √(pop V) * √H * exp (-(t / 2)) := by
      rw [sqrt_div (mul_nonneg hH hn), sqrt_mul hH, exp_neg, exp_half]
      ring
    _ = _ := by rw [mul_self_sqrt hn]

private theorem exp_le_rate {y : ℝ} (hy : 1 ≤ y) : exp (-(y / 36)) ≤ 36 * rate y := by
  have hy' : 0 < y := by linarith
  have hs : √(√y) ≤ y :=
    (sqrt_le_self_iff.mpr (.inr (one_le_sqrt.mpr hy))).trans (sqrt_le_self_iff.mpr (.inr hy))
  rw [exp_neg, rate, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (y / 36)]

private theorem terminal_factor {t y n : ℝ} (hg : 1 / 2 < g) (hg' : g < 1)
    (hn : 0 < n) (hy : 1 ≤ y) (ht : 0 ≤ t) (hstop : 2 * g * t / 3 ≤ y)
    (hscale : y / 6 ≤ t ∨ t = log n) :
    (1 + exp (g * t - y)) * exp (-(t / 2)) ≤ 72 * (rate y + (√n)⁻¹) := by
  have hgt : g * t ≤ t := mul_le_of_le_one_left ht hg'.le
  have hn' : 0 ≤ (√n)⁻¹ := by positivity
  rw [add_mul, one_mul, ← exp_add, ← sub_eq_add_neg]
  by_cases hs : y / 6 ≤ t
  · have h₀ : 0 ≤ g * t := mul_nonneg (by linarith) ht
    have h₁ : exp (-(t / 2)) ≤ exp (g * t / 3 - t / 2) :=
      exp_le_exp.mpr (by linarith)
    have h₂ : exp (g * t - y - t / 2) ≤ exp (g * t / 3 - t / 2) :=
      exp_le_exp.mpr (by linarith)
    have h₃ : exp (g * t / 3 - t / 2) ≤ exp (-(y / 36)) :=
      exp_le_exp.mpr (by linarith)
    linarith [exp_le_rate hy]
  · have hroot : exp (-(t / 2)) = (√n)⁻¹ := by
      rw [exp_neg, exp_half, hscale.resolve_left hs, exp_log hn]
    have hsmall : exp (g * t - y - t / 2) ≤ exp (-(t / 2)) :=
      exp_le_exp.mpr (by linarith)
    have hr : 0 ≤ rate y := by unfold rate; positivity
    linarith

/-- The stopping rule gives a bound uniform in the space and the terminal partition. -/
theorem stop_scale (hg : 1/2 < g) (hg' : g < 1) (hH : 1 ≤ H) (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [MetricSpace W]
      (μ : Law W) (P : Blocks W) (d t y b : ℝ), Frame P d H t → Estimates μ d H g y b K →
      1 ≤ y → 0 ≤ t → 2*g*t/3 ≤ y → (y/6 ≤ t ∨ t = log (pop W)) →
      deficit μ P ≤ pop W * (D * (rate y + (√(pop W))⁻¹)) := by
  have hH' : 0 < H := by linarith
  refine ⟨K * √H * 72, by positivity, ?_⟩
  intro W _ _ _ _ μ P d t y b hP hμ hy ht hstop hscale
  have hn : 0 < pop W := by unfold pop; positivity
  calc
    _ ≤ ∑ A ∈ P, K * (1 + exp (g * t - y)) * √(mass A) :=
      sum_le_sum fun A hA ↦ hμ.terminal t ht A (hP.inhabited A hA) (hP.width A hA)
    _ = K * (1 + exp (g * t - y)) * ∑ A ∈ P, √(mass A) := by rw [mul_sum]
    _ ≤ K * (1 + exp (g * t - y)) * (pop W * √H * exp (-(t / 2))) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_mass hP hH'.le) (by positivity)
    _ = pop W * (K * √H) * ((1 + exp (g * t - y)) * exp (-(t / 2))) := by ring
    _ ≤ pop W * (K * √H) * (72 * (rate y + (√(pop W))⁻¹)) :=
      mul_le_mul_of_nonneg_left (terminal_factor hg hg' hn hy ht hstop hscale) (by positivity)
    _ = _ := by ring

end StatMech.SpinGlass.PowerLaw.Metric
