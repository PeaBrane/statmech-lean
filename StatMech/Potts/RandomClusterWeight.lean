module

public import StatMech.Potts.Coupling
public import StatMech.Finite.Probability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite free random-cluster probabilities from FK activities

The conventions match the free case of `rcWeight`, `rcProb` and `rcEventProb` in
zijie123123/PottsContinuity-lean, revision f458b19, `PottsContinuity/Frozen/Defs.lean`
(Apache-2.0). Here the edge type and cluster counter are parameters. The transport
checks the open-edge and component counts separately and preserves every event.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E E' : Type*}

/-- Bernoulli edge parameter for constant bond activity `v`. -/
def rcParam (v : ℝ) (hv : 0 ≤ v) : Set.Icc (0 : ℝ) 1 :=
  ⟨v / (1 + v), div_nonneg hv (by positivity),
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)⟩

/-- Bernoulli mass tilted by the free component count `k`. -/
def freeRCWeight (k : (E' → Bool) → ℕ) (p q : ℝ) (ω : E' → Bool) : ℝ :=
  let n := fun b ↦ Nat.card {e // ω e = b}
  p ^ n true * (1 - p) ^ n false * q ^ k ω

variable [Fintype E']

/-- Normalized mass of one configuration. -/
def freeRCProb (k : (E' → Bool) → ℕ) (p : Set.Icc (0 : ℝ) 1) (q : Set.Ioi (0 : ℝ))
    (ω : E' → Bool) : ℝ :=
  let w := freeRCWeight k p q
  w ω / ∑ η, w η

/-- Total probability of a Boolean edge event. -/
def freeRCEventProb (k : (E' → Bool) → ℕ) (p : Set.Icc (0 : ℝ) 1) (q : Set.Ioi (0 : ℝ))
    (P : (E' → Bool) → Prop) : ℝ :=
  ∑ ω, if P ω then freeRCProb k p q ω else 0

/-- The normalizer is positive even at either deterministic Bernoulli endpoint. -/
theorem sum_freeRCWeight_pos (k : (E' → Bool) → ℕ) (p : Set.Icc (0 : ℝ) 1)
    (q : Set.Ioi (0 : ℝ)) : 0 < ∑ ω, freeRCWeight k p q ω := by
  have hq : 0 < q.val := q.property
  have hp : 0 ≤ 1 - p.val := sub_nonneg.mpr p.property.2
  refine sum_pos' (fun ω _ ↦ mul_nonneg
    (mul_nonneg (pow_nonneg p.property.1 _) (pow_nonneg hp _)) (pow_nonneg hq.le _)) ?_
  rcases p.property.2.eq_or_lt with h | h
  · refine ⟨fun _ ↦ true, mem_univ _, ?_⟩
    simpa [freeRCWeight, h] using pow_pos hq (k fun _ ↦ true)
  · refine ⟨fun _ ↦ false, mem_univ _, ?_⟩
    simpa [freeRCWeight] using mul_pos (pow_pos (sub_pos.mpr h) (Nat.card E'))
      (pow_pos hq (k fun _ ↦ false))

private theorem open_add_closed (ω : E' → Bool) :
    Nat.card {e // ω e = true} + Nat.card {e // ω e = false} = Nat.card E' := by
  simpa only [Nat.card_sum, Bool.eq_false_eq_not_eq_true] using
    Nat.card_congr (Equiv.sumCompl fun e ↦ ω e = true)

variable [Fintype V] (N : Network V E) (φ : Finset E ≃ (E' → Bool)) (k : (E' → Bool) → ℕ)
    (hcard : ∀ A : Finset E, A.card = Nat.card {e // φ A e = true})
    (hcount : ∀ A, N.count A = k (φ A))

include hcard hcount

/-- The extra Bernoulli factor is independent of the configuration. -/
theorem freeRCWeight_eq_fkMass_div (v : ℝ) (hv : 0 ≤ v) (q : ℝ) (A : Finset E) :
    freeRCWeight k (rcParam v hv) q (φ A) =
      N.fkMass (fun _ ↦ v) q A / (1 + v) ^ Nat.card E' := by
  simp only [freeRCWeight, rcParam, fkMass, bondMass, prod_const, hcard, hcount]
  rw [one_sub_div (by positivity), add_sub_cancel_right, div_pow, div_pow, one_pow,
    div_mul_div_comm, mul_one, ← pow_add, open_add_closed, div_mul_eq_mul_div]

variable [Fintype E]

/-- The partition function has exactly the same factor as a single mass. -/
theorem sum_freeRCWeight_eq_fk_total_div (v : ℝ) (hv : 0 ≤ v) (q : ℝ) (hq : 0 < q) :
    (∑ ω, freeRCWeight k (rcParam v hv) q ω) =
      (N.fk (fun _ ↦ v) (fun _ ↦ hv) q hq).total / (1 + v) ^ Nat.card E' := by
  rw [← φ.sum_comp (freeRCWeight k (rcParam v hv) q), Weight.total, sum_div]
  exact sum_congr rfl fun A _ ↦ N.freeRCWeight_eq_fkMass_div φ k hcard hcount v hv q A

/-- The two normalized laws have identical point masses under the configuration equivalence. -/
theorem fk_prob_eq_freeRCProb (v : ℝ) (hv : 0 ≤ v) (q : ℝ) (hq : 0 < q) (A : Finset E) :
    (N.fk (fun _ ↦ v) (fun _ ↦ hv) q hq).prob A =
      freeRCProb k (rcParam v hv) ⟨q, hq⟩ (φ A) := by
  rw [Weight.prob, ← div_eq_inv_mul]
  dsimp only [freeRCProb]
  rw [N.freeRCWeight_eq_fkMass_div φ k hcard hcount v hv q A,
    N.sum_freeRCWeight_eq_fk_total_div φ k hcard hcount v hv q hq,
    div_div_div_cancel_right₀ (by positivity)]
  rfl

/-- Transport any event, including events that depend on the whole configuration. -/
theorem fk_expect_eq_freeRCEventProb (v : ℝ) (hv : 0 ≤ v) (q : ℝ) (hq : 0 < q)
    (P : (E' → Bool) → Prop) :
    (N.fk (fun _ ↦ v) (fun _ ↦ hv) q hq).expect (fun A ↦ if P (φ A) then (1 : ℝ) else 0) =
      freeRCEventProb k (rcParam v hv) ⟨q, hq⟩ P := by
  rw [Weight.expect_prob, freeRCEventProb, ← φ.sum_comp]
  simp only [N.fk_prob_eq_freeRCProb φ k hcard hcount v hv q hq, mul_ite, mul_one, mul_zero]

/-- In the three-state model the activity `√3` gives the parameter `√3 / (1 + √3)`. -/
theorem fk_three_expect_eq_freeRCEventProb (P : (E' → Bool) → Prop) :
    (N.fk (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt_nonneg _) 3 (by positivity)).expect
        (fun A ↦ if P (φ A) then (1 : ℝ) else 0) =
      freeRCEventProb k (rcParam (Real.sqrt 3) (Real.sqrt_nonneg _))
        ⟨3, show 0 < (3 : ℝ) by positivity⟩ P :=
  N.fk_expect_eq_freeRCEventProb φ k hcard hcount _ (Real.sqrt_nonneg _) 3 (by positivity) P

end StatMech.Network
