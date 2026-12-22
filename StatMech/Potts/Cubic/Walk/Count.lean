module

public import StatMech.Potts.Cubic.Walk.Kernel
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Closed words by the number of steps in each direction

A closed word takes each direction as often forwards as backwards. The words with given numbers
of steps are counted by a multinomial coefficient.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic
namespace Walk

variable {d : ℕ}

/-- How often each letter occurs in a word. -/
def tally {S : Type*} {n : ℕ} (w : Fin n → S) : S →₀ ℕ := ∑ i, Finsupp.single (w i) 1

theorem tally_apply {S : Type*} {n : ℕ} (w : Fin n → S) (s : S) :
    tally w s = ∑ i, if w i = s then 1 else 0 := by
  simp [tally, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The number of words with given letter counts. -/
theorem card_tally {S : Type*} [Fintype S] {n : ℕ} (c : S →₀ ℕ) (hc : ∑ s, c s = n) :
    #{w : Fin n → S | tally w = c} = Nat.multinomial univ c := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) c n
  have hs : (c.sum fun _ m ↦ m) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, hc]
  rw [ite_eq_left hs, Finsupp.multinomial_eq_of_support_subset (subset_univ _), sum_pow',
    Fintype.piFinset_univ, MvPolynomial.coeff_sum] at h
  rw [card_filter, ← Nat.cast_id (Nat.multinomial _ _), ← h]
  refine sum_congr rfl fun w _ ↦ ?_
  have hw : ∏ i, (MvPolynomial.X (w i) : MvPolynomial S ℕ) =
      MvPolynomial.monomial (tally w) 1 := by
    rw [tally, MvPolynomial.monomial_sum_one]
    rfl
  rw [hw, MvPolynomial.coeff_monomial]

/-- The coordinates of the endpoint of a word. -/
theorem sum_move_apply {n : ℕ} (w : Fin n → Fin d × Bool) (k : Fin d) :
    (∑ i, move (w i)) k = (tally w (k, true) : ℤ) - tally w (k, false) := by
  rw [tally_apply, tally_apply, Finset.sum_apply]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨j, b⟩ := w i
  by_cases h : j = k
  · subst h; cases b <;> simp [move, dir]
  · cases b <;> simp [move, dir, h, Ne.symm h]

theorem sum_tally {S : Type*} [Fintype S] {n : ℕ} (w : Fin n → S) : ∑ s, tally w s = n := by
  simp only [tally_apply]
  rw [sum_comm]
  simp

/-- Letter counts with `m k` steps each way in direction `k`. -/
def double (m : Fin d → ℕ) : Fin d × Bool →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s ↦ m s.1

theorem sum_double (m : Fin d → ℕ) : ∑ s, double m s = 2 * ∑ k, m k := by
  simp [double, Fintype.sum_prod_type, mul_sum, two_mul]

/-- Closed words, sorted by the number of steps in each direction. -/
theorem closedWords_le_sum (d l : ℕ) :
    closedWords d (2 * l) ≤
      ∑ m ∈ piAntidiag (univ : Finset (Fin d)) l, Nat.multinomial univ (double m) := by
  have h : ({w : Fin (2 * l) → Fin d × Bool | ∑ i, move (w i) = 0} : Finset _) ⊆
      (piAntidiag (univ : Finset (Fin d)) l).biUnion fun m ↦ {w | tally w = double m} := by
    intro w hw
    rw [mem_filter] at hw
    have hk (k : Fin d) : tally w (k, true) = tally w (k, false) := by
      have := congrFun hw.2 k
      rw [sum_move_apply, Pi.zero_apply] at this
      omega
    have ht : tally w = double fun k ↦ tally w (k, true) := by
      ext ⟨k, b⟩
      cases b <;> simp [double, hk]
    refine mem_biUnion.mpr ⟨fun k ↦ tally w (k, true), ?_, by simpa using ht⟩
    have hs := sum_tally w
    rw [ht, sum_double] at hs
    simpa using hs
  rw [closedWords, Fintype.card_subtype]
  refine (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun m hm ↦ ?_))
  refine le_of_eq (Eq.trans (by congr!) (card_tally (double m) ?_))
  rw [sum_double, (mem_piAntidiag.mp hm).1]

theorem multinomial_double (m : Fin d → ℕ) :
    (Nat.multinomial univ (double m) : ℝ) =
      (2 * ∑ k, m k).factorial * ∏ k, (((m k).factorial : ℝ) ^ 2)⁻¹ := by
  have h := Nat.multinomial_spec univ (double m)
  rw [sum_double, Fintype.prod_prod_type] at h
  have h2 : ∏ k, ∏ b : Bool, (double m (k, b)).factorial = ∏ k, (m k).factorial ^ 2 :=
    prod_congr rfl fun k _ ↦ by simp [double, sq]
  rw [h2] at h
  rw [← h, prod_inv_distrib]
  push_cast
  have : (∏ k, ((m k).factorial : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp

end Walk
end StatMech.Cubic
