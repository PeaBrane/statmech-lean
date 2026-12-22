module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Bounded differences for fair signs

A function of finitely many independent fair signs that changes by at most `r i` when sign `i` is
changed has logarithmic moments at most `t² ∑ r i ² / 8` around its mean. The proof averages out one
sign at a time.
-/
@[expose] public section
noncomputable section
open Finset Function
namespace StatMech.LogConcave

variable {κ : Type*} [DecidableEq κ]

private def avg (i : κ) (m : (κ → Bool) → ℝ) (a : κ → Bool) : ℝ :=
  (m (update a i true) + m (update a i false)) / 2

private theorem flip_involutive (i : κ) :
    Involutive fun a : κ → Bool ↦ update a i (!a i) := fun a ↦ by simp

private theorem exp_avg_le {x y r : ℝ} (h : |x - y| ≤ r) :
    (Real.exp x + Real.exp y) / 2 ≤ Real.exp (r ^ 2 / 8) * Real.exp ((x + y) / 2) := by
  have e : (Real.exp x + Real.exp y) / 2 =
      Real.cosh ((x - y) / 2) * Real.exp ((x + y) / 2) := by
    rw [Real.cosh_eq, div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq _).trans
    (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at this
  linarith

variable [Fintype κ]

private theorem sum_avg (i : κ) (m : (κ → Bool) → ℝ) : ∑ a, avg i m a = ∑ a, m a := by
  have h := Equiv.sum_comp (flip_involutive i).toPerm m
  have h2 : ∀ a : κ → Bool, avg i m a = (m a + m (update a i (!a i))) / 2 := fun a ↦ by
    unfold avg
    cases hb : a i
    · rw [show update a i false = a by rw [← hb, update_eq_self], Bool.not_false, add_comm]
    · rw [show update a i true = a by rw [← hb, update_eq_self], Bool.not_true]
  simp only [h2, ← sum_div, sum_add_distrib]
  change ∑ a, m (update a i (!a i)) = _ at h
  rw [h]
  ring

private theorem average_out {m : (κ → Bool) → ℝ} {r : κ → ℝ}
    (hm : ∀ a i b, |m (update a i b) - m a| ≤ r i) (t : ℝ) (s : Finset κ) :
    ∃ m' : (κ → Bool) → ℝ, ∑ a, m' a = ∑ a, m a ∧ (∀ a i b, |m' (update a i b) - m' a| ≤ r i) ∧
      (∀ a, ∀ i ∈ s, ∀ b, m' (update a i b) = m' a) ∧
      ∑ a, Real.exp (t * m a) ≤
        Real.exp (t ^ 2 * (∑ i ∈ s, r i ^ 2) / 8) * ∑ a, Real.exp (t * m' a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨m, rfl, hm, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m', h1, h2, h3, h4⟩ := ih
    have hr (j : κ) : 0 ≤ r j := (abs_nonneg _).trans (hm (fun _ ↦ true) j true)
    have hcomm (a : κ → Bool) {j : κ} (hj : j ≠ i) (b c : Bool) :
        update (update a j b) i c = update (update a i c) j b := update_comm hj b c a
    refine ⟨avg i m', (sum_avg i m').trans h1, fun a j b ↦ ?_, fun a j hj b ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        simpa [avg] using hr j
      · simp only [avg, hcomm a hj]
        have e (p q p' q' : ℝ) : (p + q) / 2 - (p' + q') / 2 = ((p - p') + (q - q')) / 2 := by ring
        rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
        have h := (abs_add_le _ _).trans (add_le_add (h2 (update a i true) j b)
          (h2 (update a i false) j b))
        linarith
    · by_cases hj' : j = i
      · subst hj'
        simp [avg]
      · have hjs := (mem_insert.mp hj).resolve_left hj'
        simp only [avg, hcomm a hj', h3 _ j hjs]
    · refine h4.trans ?_
      rw [sum_insert hi, add_comm, mul_add, add_div, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← sum_avg i fun a ↦ Real.exp (t * m' a), mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      have hd : |t * m' (update a i true) - t * m' (update a i false)| ≤ |t| * r i := by
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        simpa using h2 (update a i false) i true
      refine (exp_avg_le hd).trans_eq ?_
      rw [mul_pow, sq_abs]
      congr 2
      unfold avg
      ring

/-- **Bounded differences for fair signs.** If changing the sign `i` moves `m` by at most `r i`,
then the exponential moments of `m` under independent fair signs are at most those of a Gaussian
centered at the mean of `m` with variance `∑ r i ² / 4`. -/
theorem sum_exp_le {m : (κ → Bool) → ℝ} {r : κ → ℝ}
    (hm : ∀ a i b, |m (update a i b) - m a| ≤ r i) (t : ℝ) :
    ((2 : ℝ) ^ Fintype.card κ)⁻¹ * ∑ a, Real.exp (t * m a) ≤
      Real.exp (t * (((2 : ℝ) ^ Fintype.card κ)⁻¹ * ∑ a, m a)) *
        Real.exp (t ^ 2 * (∑ i, r i ^ 2) / 8) := by
  obtain ⟨m', h1, -, h3, h4⟩ := average_out hm t univ
  let o : κ → Bool := fun _ ↦ true
  have hconst (a : κ → Bool) : m' a = m' o := by
    have aux (s : Finset κ) : m' (s.piecewise a o) = m' o := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [piecewise_insert, h3 _ i (mem_univ i), ih]
    simpa using aux univ
  have hcard : (univ : Finset (κ → Bool)).card = 2 ^ Fintype.card κ := by simp
  have hp : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  have hmean : ((2 : ℝ) ^ Fintype.card κ)⁻¹ * ∑ a, m a = m' o := by
    rw [← h1, sum_congr rfl fun a _ ↦ hconst a, sum_const, hcard, nsmul_eq_mul]
    push_cast
    exact inv_mul_cancel_left₀ hp.ne' _
  rw [hmean]
  rw [sum_congr rfl fun a _ ↦ congrArg (fun z ↦ Real.exp (t * z)) (hconst a), sum_const, hcard,
    nsmul_eq_mul] at h4
  push_cast at h4
  refine (mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hp).le).trans_eq ?_
  field_simp

end StatMech.LogConcave
