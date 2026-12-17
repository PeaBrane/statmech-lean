module

public import StatMech.Finite.Weight
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! Finite Gibbs averages and the pushforward of a quenched experiment. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Weight

variable {Ω S : Type*} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Weight Ω where
  mass _ := 1
  nonneg _ := zero_le_one
  pos := by simp [Fintype.card_pos]

/-- The score uses the physics convention of minus the Hamiltonian. -/
def gibbs (β : ℝ) (score : S → ℝ) : Weight S where
  mass s := Real.exp (β * score s)
  nonneg _ := (Real.exp_pos _).le
  pos := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- First draw the disorder uniformly, then normalize the spin weights at that disorder. -/
def quenched (β : ℝ) (score : Ω → ℝ) (Y : Ω → S → Ω) (f : Ω → ℝ) : ℝ :=
  (uniform Ω).expect fun J => (gibbs β (fun s => score (Y J s))).expect (f ∘ Y J)

/-- At fixed spins the change of disorder variables is a permutation. If it
preserves the partition function, the spin sum can be performed exactly. -/
theorem gauge_sum (β : ℝ) (score : Ω → ℝ) (Y : Ω → S → Ω)
    (perm : ∀ s, Function.Involutive (fun J => Y J s))
    (inv : ∀ J s, (gibbs β (fun r => score (Y (Y J s) r))).total =
      (gibbs β (fun r => score (Y J r))).total)
    (f : Ω → ℝ) :
    quenched β score Y f = (Fintype.card Ω : ℝ)⁻¹ * Fintype.card S *
      ∑ y, Real.exp (β * score y) / (gibbs β (fun r => score (Y y r))).total * f y := by
  let Z := fun J => (gibbs β (fun r => score (Y J r))).total
  let h := fun y => Real.exp (β * score y) / Z y * f y
  have he (J : Ω) :
      (gibbs β (fun s => score (Y J s))).expect (f ∘ Y J) = ∑ s, h (Y J s) := by
    simp only [expect, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    change (Z J)⁻¹ * (Real.exp (β * score (Y J s)) * f (Y J s)) =
      Real.exp (β * score (Y J s)) / Z (Y J s) * f (Y J s)
    rw [show Z (Y J s) = Z J from inv J s, div_eq_inv_mul, mul_assoc]
  unfold quenched
  simp_rw [he]
  have hr (s : S) : ∑ J, h (Y J s) = ∑ y, h y := Equiv.sum_comp (perm s).toPerm h
  have ht : (uniform Ω).total = Fintype.card Ω := by simp [total, uniform]
  rw [expect, ht]
  simp only [smul_eq_mul, show ∀ J, (uniform Ω).mass J = 1 from fun _ => rfl, one_mul]
  rw [sum_comm]
  simp_rw [hr]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

end StatMech.Weight
