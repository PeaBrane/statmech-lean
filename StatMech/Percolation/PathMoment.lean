module

public import StatMech.Finite.Bernoulli
public import StatMech.Finite.Product
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A second moment criterion for oriented site percolation. Two independent
walks use a common site only at a common time. Splitting at the first selected
meeting gives a renewal equation for their normalized joint weight. -/
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace StatMech.PathMoment

variable {D V : Type*} [AddCommMonoid V] (step : D → V) {n m : ℕ}

/-- Position after the first `k` steps, stopped at the length of the word. -/
def pos (w : Fin n → D) (k : ℕ) : V :=
  ∑ i ∈ range k, if h : i < n then step (w ⟨i, h⟩) else 0

@[simp] theorem pos_zero (w : Fin n → D) : pos step w 0 = 0 := by simp [pos]

theorem pos_succ (w : Fin n → D) {i : ℕ} (hi : i < n) :
    pos step w (i + 1) = pos step w i + step (w ⟨i, hi⟩) := by
  simp only [pos, sum_range_succ, dite_eq_left hi]

theorem pos_end (w : Fin n → D) : pos step w n = ∑ i, step (w i) :=
  (sum_fin_eq_sum_range fun i ↦ step (w i)).symm

private theorem pos_append (u : Fin m → D) (w : Fin n → D) (k : ℕ) :
    pos step (Fin.append u w) (m + k) = (∑ i, step (u i)) + pos step w k := by
  unfold pos
  rw [sum_range_add, sum_fin_eq_sum_range (fun i ↦ step (u i))]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have h := mem_range.mp hi
    rw [dite_eq_left (show i < m + n by omega), dite_eq_left h]
    exact congrArg step (Fin.append_left u w ⟨i, h⟩)
  · refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : i < n
    · rw [dite_eq_left (show m + i < m + n by omega), dite_eq_left h]
      exact congrArg step (Fin.append_right u w ⟨i, h⟩)
    · rw [dite_eq_right (show ¬m + i < m + n by omega), dite_eq_right h]

private theorem expand_prod (f : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ range n, f i =
      1 + ∑ i ∈ range n, (f i - 1) * ∏ j ∈ range (n - (i + 1)), f (i + 1 + j) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ', sum_range_succ', ← add_assoc]
    have h : (∑ i ∈ range n, (f (i + 1) - 1) *
        ∏ j ∈ range (n + 1 - (i + 1 + 1)), f (i + 1 + 1 + j)) =
        ∑ i ∈ range n, (f (i + 1) - 1) *
        ∏ j ∈ range (n - (i + 1)), f (i + 1 + j + 1) := by
      simp only [Nat.add_sub_add_right, Nat.add_right_comm _ 1 _]
    rw [h, ← ih (fun i ↦ f (i + 1))]
    simp only [Nat.add_sub_cancel, Nat.zero_add, Nat.add_comm 1]
    ring

section Moment

variable [Fintype D] [DecidableEq V]

/-- Collision probability after independently choosing two words of length `n`. -/
def meet (n : ℕ) : ℝ :=
  𝔼 w : Fin n → D, 𝔼 z : Fin n → D, if (∑ i, step (w i)) = (∑ i, step (z i)) then (1 : ℝ) else 0

theorem meet_nonneg (n : ℕ) : 0 ≤ meet step n := by
  refine expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ ?_
  split <;> simp

private theorem expect_append (m n : ℕ) (f : (Fin (m + n) → D) → ℝ) :
    (𝔼 w, f w) = 𝔼 u, 𝔼 w, f (Fin.append u w) := by
  rw [← expect_product univ univ (fun p : (Fin m → D) × (Fin n → D) ↦
    f (Fin.append p.1 p.2)), univ_product_univ]
  exact (Fintype.expect_equiv (Fin.appendEquiv m n) _ _ fun _ ↦ rfl).symm

variable (p : ℝ)

/-- Each common occupied site saves one factor of the site probability. -/
def factor (w z : Fin n → D) (i : ℕ) : ℝ :=
  if pos step w (i + 1) = pos step z (i + 1) then p⁻¹ else 1

/-- Expected normalized contribution of a pair of paths to the second moment. -/
def pairMoment (n : ℕ) : ℝ :=
  𝔼 w : Fin n → D, 𝔼 z : Fin n → D, ∏ i ∈ range n, factor step p w z i

private theorem expect_split (m n : ℕ)
    (f : (Fin m → D) → (Fin m → D) → ℝ) (g : (Fin n → D) → (Fin n → D) → ℝ)
    (h : (Fin (m + n) → D) → (Fin (m + n) → D) → ℝ)
    (happ : ∀ u v w z, h (Fin.append u w) (Fin.append v z) = f u v * g w z) :
    (𝔼 w, 𝔼 z, h w z) = (𝔼 u, 𝔼 v, f u v) * (𝔼 w, 𝔼 z, g w z) := by
  rw [expect_append m n, expect_mul]
  refine expect_congr rfl fun u _ ↦ ?_
  simp only [expect_append m n, happ]
  rw [expect_comm, expect_mul]
  exact expect_congr rfl fun v _ ↦ by simp only [mul_expect]

variable [IsCancelAdd V]

private theorem contact_term (k n : ℕ) :
    (𝔼 w : Fin (k + 1 + n) → D, 𝔼 z : Fin (k + 1 + n) → D,
      (factor step p w z k - 1) * ∏ j ∈ range n, factor step p w z (k + 1 + j)) =
      meet step (k + 1) * ((p⁻¹ - 1) * pairMoment step p n) := by
  unfold meet pairMoment
  rw [mul_expect _ _ (p⁻¹ - 1)]
  conv_rhs => rhs; arg 2; ext; rw [mul_expect]
  apply expect_split (k + 1) n
  intro u v w z
  have hhead (a : Fin (k + 1) → D) (b : Fin n → D) :
      pos step (Fin.append a b) (k + 1) = ∑ i, step (a i) := by
    simpa using pos_append step a b 0
  by_cases hc : (∑ i, step (u i)) = (∑ i, step (v i))
  · simp only [factor, hhead, hc, ↓reduceIte, one_mul]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Nat.add_assoc (k + 1) j 1, pos_append, pos_append, hc]
    simp only [add_right_inj]
  · simp only [factor, hhead, hc, ↓reduceIte, sub_self, zero_mul]

variable [Nonempty D]

/-- Splitting the product expansion at the earliest selected contact restarts
the independent walks at a shared location. -/
theorem pairMoment_renewal (n : ℕ) :
    pairMoment step p n =
      1 + ∑ k ∈ range n, meet step (k + 1) * ((p⁻¹ - 1) * pairMoment step p (n - (k + 1))) := by
  unfold pairMoment
  simp only [expand_prod _ n, expect_add_distrib, expect_sum_comm, Fintype.expect_const]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from mem_range.mp hk)
  rw [Nat.add_sub_cancel_left]
  exact contact_term step p k m

theorem pairMoment_le_two (hp : 0 < p) (hle : p ≤ 1) (n : ℕ)
    (hm : (∑ k ∈ range n, meet step (k + 1)) ≤ p / 2) : pairMoment step p n ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [pairMoment_renewal]
    have hinv : 0 ≤ p⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hp).mpr hle)
    calc
      _ ≤ 1 + ∑ k ∈ range n, meet step (k + 1) * (p⁻¹ * 2) := by
        refine add_le_add le_rfl (sum_le_sum fun k hk ↦ ?_)
        have hk' := mem_range.mp hk
        have hlt : n - (k + 1) < n := by omega
        apply mul_le_mul_of_nonneg_left _ (meet_nonneg step _)
        apply (mul_le_mul_of_nonneg_left (ih _ hlt ?_) hinv).trans
        · exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        · refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hlt.le) ?_) hm
          exact fun i _ _ ↦ meet_nonneg step _
      _ ≤ 1 + p / 2 * (p⁻¹ * 2) := by
        rw [← sum_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
      _ = 2 := by field_simp; ring

end Moment

section Sites

variable (p : ℝ) {T : Type*} [DecidableEq T]

private def traceSet (site : V → T) (w : Fin n → D) : Finset T :=
  (range n).image fun i ↦ site (pos step w (i + 1))

private def occupied (A : Finset T) (X : T → Bool) : ℝ := by
  classical
  exact if ∀ t ∈ A, X t = true then 1 else 0

private theorem occupied_union (A B : Finset T) (X : T → Bool) :
    occupied (A ∪ B) X = occupied A X * occupied B X := by
  classical
  have h : (∀ t ∈ A ∪ B, X t = true) ↔ (∀ t ∈ A, X t = true) ∧ (∀ t ∈ B, X t = true) := by
    simp only [mem_union, or_imp, forall_and]
  simp only [occupied, h]
  split_ifs <;> simp_all

variable (q : T → Set.Icc (0 : ℝ) 1)

private theorem occupied_mass [Fintype T] (A : Finset T) (hq : ∀ t ∈ A, (q t).val = p) :
    ∑ X, (Weight.product fun t ↦ Weight.bernoulli (q t)).prob X * occupied A X = p ^ A.card := by
  let f (t : T) (b : Bool) : ℝ :=
    (Weight.bernoulli (q t)).prob b * (if t ∈ A → b = true then 1 else 0)
  have h (t : T) : ∑ b, f t b = if t ∈ A then p else 1 := by
    by_cases ht : t ∈ A
    · simp [f, Weight.prob, Weight.total, Weight.bernoulli, ht, hq t ht]
    · simp only [f, ht, false_implies, ↓reduceIte, mul_one, Weight.sum_prob]
  calc
    _ = ∑ X : T → Bool, ∏ t, f t (X t) := by
      refine sum_congr rfl fun X _ ↦ ?_
      simp only [Weight.product_prob, f, prod_mul_distrib, prod_boole, occupied, mem_univ,
        forall_const]
      congr 1
      split_ifs <;> rfl
    _ = ∏ t, ∑ b, f t b := (Fintype.prod_sum f).symm
    _ = p ^ A.card := by
      simp_rw [h]
      rw [← prod_filter (fun t ↦ t ∈ A) (fun _ ↦ p)]
      simp

variable (site : V → T)
  (hsite : ∀ (w z : Fin n → D) (i j : ℕ), i < n → j < n →
    site (pos step w (i + 1)) = site (pos step z (j + 1)) →
      i = j ∧ pos step w (i + 1) = pos step z (j + 1))
  (hq : ∀ (w : Fin n → D) (i : ℕ), i < n → (q (site (pos step w (i + 1)))).val = p)

omit [DecidableEq T] in
include hsite in
private theorem trace_inj (w : Fin n → D) :
    Set.InjOn (fun i ↦ site (pos step w (i + 1))) ↑(range n) :=
  fun i hi j hj h ↦ (hsite w w i j (mem_range.mp hi) (mem_range.mp hj) h).1

include hsite in
private theorem trace_card (w : Fin n → D) : (traceSet step site w).card = n := by
  rw [traceSet, card_image_of_injOn (trace_inj step site hsite w), card_range]

include hsite in
private theorem trace_inter [DecidableEq V] (w z : Fin n → D) :
    (traceSet step site w ∩ traceSet step site z).card =
      ((range n).filter fun i ↦ pos step w (i + 1) = pos step z (i + 1)).card := by
  let C := (range n).filter fun i ↦ pos step w (i + 1) = pos step z (i + 1)
  have h : traceSet step site w ∩ traceSet step site z =
      C.image (fun i ↦ site (pos step w (i + 1))) := by
    ext t
    simp only [traceSet, C, mem_inter, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, j, hj, he⟩
      obtain ⟨rfl, hp⟩ := hsite z w j i hj hi he
      exact ⟨_, ⟨hi, hp.symm⟩, rfl⟩
    · rintro ⟨i, ⟨hi, he⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, i, hi, congrArg site he.symm⟩
  rw [h]
  exact card_image_of_injOn ((trace_inj step site hsite w).mono
    (show (C : Set ℕ) ⊆ ↑(range n) from fun _ h ↦ (mem_filter.mp h).1))

include hq in
private theorem trace_param (w : Fin n → D) : ∀ t ∈ traceSet step site w, (q t).val = p := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  exact hq w i (mem_range.mp hi)

private def score (w : Fin n → D) (X : T → Bool) :=
  occupied (traceSet step site w) X / p ^ n

variable [Fintype T]

include hsite hq in
private theorem score_mean (hp : 0 < p) (w : Fin n → D) :
    ∑ X, (Weight.product fun t ↦ Weight.bernoulli (q t)).prob X * score step p site w X = 1 := by
  simp only [score, ← mul_div_assoc, ← sum_div]
  rw [occupied_mass p q _ (trace_param step p q site hq w), trace_card step site hsite,
    div_self (pow_ne_zero _ hp.ne')]

variable [DecidableEq V]

include hsite hq in
private theorem score_pair (hp : 0 < p) (w z : Fin n → D) :
    (∑ X, (Weight.product fun t ↦ Weight.bernoulli (q t)).prob X *
      (score step p site w X * score step p site z X)) =
      ∏ i ∈ range n, factor step p w z i := by
  let A := traceSet step site w
  let B := traceSet step site z
  have hparam : ∀ t ∈ A ∪ B, (q t).val = p := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact trace_param step p q site hq w t ht
    · exact trace_param step p q site hq z t ht
  have hc : (A ∪ B).card + (A ∩ B).card = n + n := by
    rw [card_union_add_card_inter, trace_card step site hsite, trace_card step site hsite]
  simp only [score, div_mul_div_comm, ← occupied_union]
  simp only [← mul_div_assoc, ← sum_div]
  rw [occupied_mass p q _ hparam, ← pow_add, ← hc, pow_add]
  unfold factor
  rw [← prod_filter (fun i ↦ pos step w (i + 1) = pos step z (i + 1)) (fun _ ↦ p⁻¹),
    prod_const, ← trace_inter step site hsite w z, inv_pow]
  field_simp
  rfl

end Sites

/-- The elementary second moment bound from `4z ≤ 4 + z²` on the event.
It suffices that the score vanishes off the event. -/
theorem half_le_of_second_moment {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (Z : Ω → ℝ)
    (P : Ω → Prop) [DecidablePred P] (hoff : ∀ x, ¬P x → Z x = 0)
    (hmean : ∑ x, μ.prob x * Z x = 1) (hsecond : ∑ x, μ.prob x * (Z x * Z x) ≤ 2) :
    1 / 2 ≤ ∑ x, if P x then μ.prob x else 0 := by
  have h : 4 * (∑ x, μ.prob x * Z x) ≤
      4 * (∑ x, if P x then μ.prob x else 0) + ∑ x, μ.prob x * (Z x * Z x) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : P x
    · rw [ite_eq_left hx]
      linarith only [mul_nonneg (μ.prob_nonneg x) (sq_nonneg (Z x - 2))]
    · simp [hx, hoff x hx]
  linarith only [h, hmean, hsecond]

open scoped Classical in
/-- Independent sites carry an occupied path of length `n` with probability
at least one half under a bound on the sum of meeting probabilities. The
site map only needs to separate levels and locations on the visited region.
The initial vertex is excluded from the test. -/
theorem survival [Fintype D] [Nonempty D] [IsCancelAdd V] [DecidableEq V]
    {T : Type*} [Fintype T] [DecidableEq T] (n : ℕ) (p : ℝ) (hp : 0 < p) (hle : p ≤ 1)
    (hm : (∑ k ∈ range n, meet step (k + 1)) ≤ p / 2)
    (site : V → T) (q : T → Set.Icc (0 : ℝ) 1)
    (hsite : ∀ (w z : Fin n → D) (i j : ℕ), i < n → j < n →
      site (pos step w (i + 1)) = site (pos step z (j + 1)) →
        i = j ∧ pos step w (i + 1) = pos step z (j + 1))
    (hq : ∀ (w : Fin n → D) (i : ℕ), i < n → (q (site (pos step w (i + 1)))).val = p) :
    1 / 2 ≤ ∑ X : T → Bool, if ∃ w : Fin n → D, ∀ i < n, X (site (pos step w (i + 1))) = true
      then (Weight.product fun t ↦ Weight.bernoulli (q t)).prob X else 0 := by
  let μ := Weight.product fun t ↦ Weight.bernoulli (q t)
  let Z (X : T → Bool) := 𝔼 w : Fin n → D, score step p site w X
  refine half_le_of_second_moment μ Z _ ?_ ?_ ?_
  · intro X hX
    refine expect_eq_zero fun w _ ↦ ?_
    have h : ¬∀ t ∈ traceSet step site w, X t = true := by
      intro hall
      exact hX ⟨w, fun i hi ↦ hall _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)⟩
    simp [score, occupied, h]
  · simp only [Z, mul_expect, ← expect_sum_comm]
    exact (expect_congr rfl fun w _ ↦ score_mean step p q site hsite hq hp w).trans
      (Fintype.expect_const 1)
  · apply le_trans _ (pairMoment_le_two step p hp hle n hm)
    simp only [Z, Fintype.expect_mul_expect]
    simp only [mul_expect, ← expect_sum_comm]
    exact le_of_eq (expect_congr rfl fun w _ ↦ expect_congr rfl fun z _ ↦
      score_pair step p q site hsite hq hp w z)

end StatMech.PathMoment
