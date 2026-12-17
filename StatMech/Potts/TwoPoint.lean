module

public import StatMech.Potts.Coupling
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Uniform colors agree with probability 1/q on distinct components. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech

variable {I V E : Type*} [DecidableEq I] (C : Type*) [Fintype C] [Nonempty C]

/-- Exchange a spare independent color with the color assigned to one component. -/
def spareSwap (b : I) : ((I → C) × C) ≃ ((I → C) × C) :=
  let f := fun x : (I → C) × C => (Function.update x.1 b x.2, x.1 b)
  have h : Function.Involutive f := by
    rintro ⟨σ, c⟩
    simp [f]
  ⟨f, f, h, h⟩

variable [Fintype I]

omit [Nonempty C] in
theorem uniform_pair_count (a b : I) (hab : a ≠ b) :
    (Fintype.card C : ℝ) * (∑ f : I → C, if f a = f b then (1 : ℝ) else 0) =
      Fintype.card (I → C) := by
  have h := (spareSwap C b).sum_comp
    (fun x : (I → C) × C => if x.1 a = x.1 b then (1 : ℝ) else 0)
  simp only [Fintype.sum_prod_type] at h
  change (∑ x : I → C, ∑ y : C, if Function.update x b y a = Function.update x b y b
    then (1 : ℝ) else 0) = _ at h
  simp only [Function.update_of_ne hab, Function.update_self] at h
  rw [sum_comm (f := fun x : I → C => fun _ : C => if x a = x b then (1 : ℝ) else 0)] at h
  simpa using h.symm

namespace Network
variable (G : Network V E) [Fintype V]

theorem pair_colorMean (A : Finset E) (x y : V) :
    G.colorMean A (fun σ : V → C => if σ x = σ y then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ)⁻¹ + (1 - (Fintype.card C : ℝ)⁻¹) *
        (if G.Linked A x y then 1 else 0) := by
  have hq : (Fintype.card C : ℝ) ≠ 0 := by positivity
  have hk : (Fintype.card C : ℝ) ^ G.count A ≠ 0 := by positivity
  unfold colorMean
  simp only [Function.comp_apply, smul_eq_mul]
  by_cases h : G.Linked A x y
  · rw [ite_eq_left h]
    unfold Linked at h
    simp [h, count, hq]
  rw [ite_eq_right h, mul_zero, add_zero]
  have hc := uniform_pair_count C _ _ h
  rw [Fintype.card_fun, Nat.cast_pow] at hc
  change _ = (Fintype.card C : ℝ) ^ G.count A at hc
  rw [mul_comm, ← eq_div_iff hq] at hc
  rw [hc]
  field_simp

variable [Fintype E]

theorem spin_pair (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (x y : V) :
    (G.potts v hv C).expect (fun σ => if σ x = σ y then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ)⁻¹ + (1 - (Fintype.card C : ℝ)⁻¹) *
        (G.fk v hv (Fintype.card C) (by positivity)).expect
          (fun A => if G.Linked A x y then (1 : ℝ) else 0) := by
  rw [G.edwards_sokal v hv]
  simp_rw [G.pair_colorMean C]
  rw [Weight.expect_add, Weight.expect_const]
  congr 1
  exact Weight.expect_smul _ _ (fun A => if G.Linked A x y then (1 : ℝ) else 0)

end Network
end StatMech
