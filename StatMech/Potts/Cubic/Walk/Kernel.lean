module

public import StatMech.Potts.Cubic.Torus

/-!
# Closed words and the walk kernel on the periodic cube

A word is a list of unit steps. The kernel after `j` steps counts words of length `j` between
two sites, divided by the number of all words. Short closed words on the periodic cube are the
closed words of the integer lattice.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

def move {d : ℕ} (s : Fin d × Bool) : Site d := if s.2 then dir s.1 else -dir s.1

def closedWords (d j : ℕ) : ℕ := Fintype.card {w : Fin j → Fin d × Bool // ∑ i, move (w i) = 0}

/-- Return probability of simple random walk on the integer lattice after `2 * l` steps. -/
def ret (d l : ℕ) : ℝ := closedWords d (2 * l) / (2 * d : ℝ) ^ (2 * l)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d N : ℕ} [NeZero N]

/-- The kernel of `j` steps on the torus. -/
def kernel (j : ℕ) (x y : Torus d N) : ℝ := (avg^[j]) (Pi.single y 1) x

namespace Walk

/-- The reverse of a step. -/
def back (s : Fin d × Bool) : Fin d × Bool := (s.1, !s.2)

theorem back_back (s : Fin d × Bool) : back (back s) = s := by simp [back]

theorem move_back (s : Fin d × Bool) : move (back s) = -move s := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [back, move]

/-- A unit step on the periodic cube. -/
def step (N : ℕ) (s : Fin d × Bool) : Torus d N := fun i ↦ (move s i : ZMod N)

omit [NeZero N] in
theorem step_true (i : Fin d) : step N (i, true) = shift N i := by
  ext j
  by_cases h : j = i
  · subst h; simp [step, move, dir, shift]
  · simp [step, move, dir, shift, h]

omit [NeZero N] in
theorem step_back (s : Fin d × Bool) : step N (back s) = -step N s := by
  ext j
  simp [step, move_back]

omit [NeZero N] in
theorem step_false (i : Fin d) : step N (i, false) = -shift N i := by
  rw [← step_true, ← step_back]; rfl

omit [NeZero N] in
theorem avg_eq (f : Torus d N → ℝ) (x : Torus d N) :
    avg f x = (2 * d : ℝ)⁻¹ * ∑ s : Fin d × Bool, f (x + step N s) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.sum_bool, step_true, step_false, sub_eq_add_neg]

omit [NeZero N] in
/-- Iterated averages are averages over words. -/
theorem iterate_eq (j : ℕ) (f : Torus d N → ℝ) (x : Torus d N) :
    avg^[j] f x = ((2 * d : ℝ) ^ j)⁻¹ *
      ∑ w : Fin j → Fin d × Bool, f (x + ∑ i, step N (w i)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', avg_eq, pow_succ',
      mul_inv (2 * d : ℝ) ((2 * d : ℝ) ^ j), mul_assoc]
    simp only [ih]
    refine congrArg _ ?_
    rw [← mul_sum]
    refine congrArg _ ?_
    rw [← (Fin.consEquiv fun _ ↦ Fin d × Bool).sum_comp]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc]

theorem iterate_sum (j : ℕ) (f : Torus d N → ℝ) (x : Torus d N) :
    avg^[j] f x = ∑ y, kernel j x y * f y := by
  simp only [kernel, iterate_eq, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp [Pi.single_apply]

omit [NeZero N] in
theorem kernel_eq (j : ℕ) (x y : Torus d N) :
    kernel j x y = ((2 * d : ℝ) ^ j)⁻¹ *
      #{w : Fin j → Fin d × Bool | x + ∑ i, step N (w i) = y} := by
  rw [kernel, iterate_eq]
  simp [Pi.single_apply]

theorem kernel_add (a b : ℕ) (x y : Torus d N) :
    kernel (a + b) x y = ∑ z, kernel a x z * kernel b z y := by
  rw [kernel, Function.iterate_add_apply, iterate_sum]
  rfl

theorem norm1_add_le (x y : Site d) : norm1 (x + y) ≤ norm1 x + norm1 y := by
  rw [norm1, norm1, norm1, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _

theorem norm1_move (s : Fin d × Bool) : norm1 (move s) = 1 := by
  have h (k : Fin d) : (move s k).natAbs = if k = s.1 then 1 else 0 := by
    obtain ⟨i, b⟩ := s
    by_cases hk : k = i
    · subst hk; cases b <;> simp [move, dir]
    · cases b <;> simp [move, dir, hk]
  simp [norm1, h]

/-- A word of length `j` ends at distance at most `j`. -/
theorem norm1_sum_le {j : ℕ} (w : Fin j → Fin d × Bool) : norm1 (∑ i, move (w i)) ≤ j := by
  refine (Finset.le_sum_of_subadditive norm1 (by simp [norm1]) norm1_add_le _ _).trans ?_
  simp [norm1_move]

theorem natAbs_le_norm1 (x : Site d) (k : Fin d) : (x k).natAbs ≤ norm1 x :=
  single_le_sum (f := fun k ↦ (x k).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)

omit [NeZero N] in
theorem sum_step {j : ℕ} (w : Fin j → Fin d × Bool) (k : Fin d) :
    (∑ i, step N (w i)) k = (((∑ i, move (w i)) k : ℤ) : ZMod N) := by
  simp [step, Finset.sum_apply]

/-- Words shorter than the side close on the periodic cube only if they close on the lattice. -/
theorem sum_step_eq_zero {j : ℕ} (hj : j < N) (w : Fin j → Fin d × Bool) :
    ∑ i, step N (w i) = 0 ↔ ∑ i, move (w i) = 0 := by
  constructor
  · intro h
    ext k
    have hk := congrFun h k
    rw [sum_step, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hk ?_
    have h1 := (natAbs_le_norm1 _ k).trans (norm1_sum_le w)
    rw [Int.natAbs_natCast]
    omega
  · intro h
    ext k
    rw [sum_step, h]
    simp

/-- An average of a bounded function is bounded, also in dimension zero. -/
theorem avg_le {f : Torus d N → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, f x ≤ c) (x : Torus d N) :
    avg f x ≤ c := by
  rw [avg_eq]
  have h : ∑ s : Fin d × Bool, f (x + step N s) ≤ (2 * d : ℝ) * c := by
    refine (sum_le_sum fun s _ ↦ hf _).trans (le_of_eq ?_)
    simp [mul_comm]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hc
  · have : (0 : ℝ) < 2 * d := by positivity
    rw [inv_mul_le_iff₀ this]
    exact h

theorem kernel_succ_le {j : ℕ} {c : ℝ} (hc : 0 ≤ c) {y : Torus d N}
    (h : ∀ x, kernel j x y ≤ c) (x : Torus d N) : kernel (j + 1) x y ≤ c := by
  rw [kernel, Function.iterate_succ_apply']
  exact avg_le hc h x

theorem ret_nonneg (d l : ℕ) : 0 ≤ ret d l := by unfold ret; positivity

end Walk

open Walk

/-- Iterated averages are sums against the kernel. -/
theorem avg_iterate (hd : 0 < d) (j : ℕ) (f : Torus d N → ℝ) (x : Torus d N) :
    avg^[j] f x = ∑ y, kernel j x y * f y := iterate_sum j f x

theorem kernel_nonneg (j : ℕ) (x y : Torus d N) : 0 ≤ kernel j x y := by
  rw [kernel_eq]; positivity

theorem kernel_symm (j : ℕ) (x y : Torus d N) : kernel j x y = kernel j y x := by
  rw [kernel_eq, kernel_eq]
  congr 2
  refine card_nbij' (fun w i ↦ back (w i)) (fun w i ↦ back (w i)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    simp [step_back, ← hw]
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    simp [step_back, ← hw]
  · intro w _; simp [back_back]
  · intro w _; simp [back_back]

/-- The kernel is a probability distribution in the endpoint. -/
theorem kernel_sum (hd : 0 < d) (j : ℕ) (x : Torus d N) : ∑ y, kernel j x y = 1 := by
  have h := avg_iterate hd j (fun _ ↦ (1 : ℝ)) x
  simp only [mul_one] at h
  rw [← h, iterate_eq]
  have : (d : ℝ) ≠ 0 := by positivity
  simp [mul_comm]
  field_simp

/-- Short walks return on the periodic cube as often as on the lattice. -/
theorem kernel_self {l : ℕ} (hl : 2 * l < N) (x : Torus d N) : kernel (2 * l) x x = ret d l := by
  rw [kernel_eq, ret, closedWords, Fintype.card_subtype, div_eq_inv_mul]
  congr 3
  ext w
  simp [sum_step_eq_zero hl]

/-- Cauchy-Schwarz: an even number of steps most likely returns. -/
private theorem kernel_even_le {l : ℕ} (hl : 2 * l < N) (x y : Torus d N) :
    kernel (2 * l) x y ≤ ret d l := by
  have hx := kernel_self hl x
  have hy := kernel_self hl y
  rw [two_mul, kernel_add] at hx hy ⊢
  have h : ∑ z, kernel l x z * kernel l z y ≤
      ∑ z, 2⁻¹ * (kernel l x z * kernel l z x + kernel l y z * kernel l z y) := by
    refine sum_le_sum fun z _ ↦ ?_
    rw [kernel_symm l z x, kernel_symm l y z]
    nlinarith [sq_nonneg (kernel l x z - kernel l z y)]
  rw [← mul_sum, sum_add_distrib, hx, hy] at h
  linarith

/-- After few steps no endpoint is more likely than an even return. -/
theorem kernel_le {j : ℕ} (hj : 2 * j < N) (x y : Torus d N) : kernel j x y ≤ ret d (j / 2) := by
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [Nat.mul_div_cancel_left l two_pos]
    exact kernel_even_le (by omega) x y
  · rw [show (2 * l + 1) / 2 = l by omega]
    exact kernel_succ_le (ret_nonneg d l) (fun x ↦ kernel_even_le (by omega) x y) x

/-- A walk cannot go further than its number of steps. -/
theorem kernel_eq_zero {j : ℕ} {x y : Torus d N} (h : j < torusDist x y) : kernel j x y = 0 := by
  rw [kernel_eq, filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, mul_zero]
  intro w _ hw
  refine absurd h (not_lt.mpr (le_trans (sum_le_sum fun k _ ↦ ?_) (norm1_sum_le w)))
  have hk : x k - y k = -(((∑ i, move (w i)) k : ℤ) : ZMod N) := by
    rw [← sum_step, ← hw]; simp
  rw [hk, ZMod.natAbs_valMinAbs_neg]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

/-- Returns become less likely with time. -/
theorem ret_antitone (d : ℕ) : Antitone (ret d) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  let x : Torus d (2 * l + 1 + 1 + 1) := 0
  have h := kernel_even_le (d := d) (N := 2 * l + 1 + 1 + 1) (l := l) (by omega)
  rw [← kernel_self (N := 2 * l + 1 + 1 + 1) (l := l + 1) (by omega) x]
  exact kernel_succ_le (ret_nonneg d l) (kernel_succ_le (ret_nonneg d l) fun y ↦ h y x) x

end StatMech.Cubic
