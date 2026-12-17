module

public import StatMech.Ising.Tilt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two observables of satisfaction signs and their induced changes of bias. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Indicator of the event that every edge in F is satisfied. -/
def allSatisfied (F : Finset E) (y : E → Bool) : ℝ :=
  if ∀ e ∈ F, y e = false then 1 else 0

def exponential (F : Finset E) (s : E → ℝ) (y : E → Bool) : ℝ :=
  exp (∑ e ∈ F, s e * sign (y e))

def force (F : Finset E) (t : E → ℝ) (e : E) : ℝ := if e ∈ F then 1 else t e

def shift (F : Finset E) (β : ℝ) (a s : E → ℝ) (e : E) : ℝ :=
  if e ∈ F then tanh (β * a e + s e) else bias β a e

theorem tanh_strict : StrictMono tanh := by
  intro x y h
  rw [tanh_eq, tanh_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h' : exp x * exp (-y) < exp y * exp (-x) := by
    rw [← exp_add, ← exp_add]
    exact exp_lt_exp.mpr (by linarith)
  linarith

private theorem coin_exp (x : ℝ) (b : Bool) :
    coin (tanh x) b = exp (x * sign b) / (2 * cosh x) := by
  have hc := cosh_pos x
  cases b <;> simp [coin, sign, tanh_eq_sinh_div_cosh]
  · rw [← cosh_add_sinh x]
    field_simp
  · rw [← cosh_sub_sinh x]
    field_simp
    ring

theorem coin_shift (x s : ℝ) (b : Bool) :
    coin (tanh x) b * exp (s * sign b) = cosh (x + s) / cosh x * coin (tanh (x + s)) b := by
  rw [coin_exp, coin_exp, add_mul, exp_add]
  have h := cosh_pos x
  have h' := cosh_pos (x+s)
  ring_nf
  field_simp

theorem allSatisfied_product (F : Finset E) (y : E → Bool) :
    allSatisfied F y = ∏ e ∈ F, (if y e = false then 1 else 0 : ℝ) := by
  by_cases h : ∀ e ∈ F, y e = false
  · rw [allSatisfied, ite_eq_left h]
    exact (prod_eq_one fun e he => ite_eq_left (h e he)).symm
  rw [allSatisfied, ite_eq_right h]
  push Not at h
  obtain ⟨e, he, hy⟩ := h
  exact (prod_eq_zero he (ite_eq_right hy)).symm

private theorem restrict {F : Finset E} (f : E → ℝ) :
    (∏ e ∈ F, f e) = ∏ e, if e ∈ F then f e else 1 := by
  rw [← prod_filter]
  simp

theorem force_identity (F : Finset E) (t : E → ℝ) (y : E → Bool) :
    (∏ e, coin (t e) (y e)) * allSatisfied F y =
      (∏ e ∈ F, (1 + t e) / 2) * ∏ e, coin (force F t e) (y e) := by
  rw [allSatisfied_product, restrict (F := F), restrict (F := F) (fun e => (1 + t e) / 2),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ F
  · cases h : y e <;> norm_num [force, he, coin, sign]
  · simp [force, he]

theorem shift_identity (F : Finset E) (β : ℝ) (a s : E → ℝ) (y : E → Bool) :
    (∏ e, coin (bias β a e) (y e)) * exponential F s y =
      (∏ e ∈ F, cosh (β * a e + s e) / cosh (β * a e)) *
      ∏ e, coin (shift F β a s e) (y e) := by
  rw [exponential, Real.exp_sum, restrict (F := F), restrict (F := F) (fun e => cosh (β * a e + s e) / cosh (β * a e)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ F
  · simpa only [he, ite_true, shift, bias] using coin_shift (β * a e) (s e) (y e)
  · simp [shift, he]

end StatMech.Tilt
