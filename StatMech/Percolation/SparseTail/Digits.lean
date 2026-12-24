module

public import StatMech.Percolation.PowersOfTwo.Majority
import Mathlib.Data.Nat.Choose.Central

/-!
# Numbers with few digits

Let `E 0, E 1, …` grow at least by the factor `2 w + 1` in each step. A number `∑ i, a i * E i` with
digits `a i ≤ w` determines its digits, and two such numbers have distance at least `E 0 / 2`.

A point `u` of a cube gives the sum of the steps `F i` over the digits with `u i = 1`. If each of
the steps `E 0, …, E (p - 1)` occurs `2 n` times, then a proportion of at most `(2 n + 1)^(-p / 2)`
of the cube gives the same sum.

* `Digits.le_two_mul_abs_sub`: the distance.
* `Digits.card_lift_le`: the number of points with the same sum.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Excess.Digits
open CubeSplit (toggle)

/-! ### Digits -/

section Value

variable {p w : ℕ} {E : ℕ → ℕ} {a a' : Fin p → ℕ}

/-- The number with the digits `a`, where the digit `i` counts `E i`. -/
def value (E : ℕ → ℕ) (a : Fin p → ℕ) : ℕ := ∑ i, a i * E i

theorem two_mul_value_le (hE : ∀ j < p, (2 * w + 1) * E j ≤ E (j + 1)) (ha : ∀ i, a i ≤ w) :
    2 * value E a ≤ E p := by
  induction p with
  | zero => simp [value]
  | succ p ih =>
    have h := ih (a := fun i ↦ a i.castSucc) (fun j hj ↦ hE j (by omega)) fun i ↦ ha _
    have h₁ := hE p p.lt_succ_self
    have h₂ := Nat.mul_le_mul_right (E p) (ha (Fin.last p))
    rw [value] at h ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at h ⊢
    linarith

theorem zero_le (hE : ∀ j < p, (2 * w + 1) * E j ≤ E (j + 1)) : E 0 ≤ E p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih =>
    refine (ih fun j hj ↦ hE j (by omega)).trans (le_trans ?_ (hE p p.lt_succ_self))
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- **Different digits give distant numbers.** -/
theorem le_two_mul_abs_sub (hE : ∀ j < p, (2 * w + 1) * E j ≤ E (j + 1)) (ha : ∀ i, a i ≤ w)
    (ha' : ∀ i, a' i ≤ w) (hne : a ≠ a') : (E 0 : ℤ) ≤ 2 * |(value E a : ℤ) - value E a'| := by
  induction p with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ p ih =>
    have hE' (j : ℕ) (hj : j < p) : (2 * w + 1) * E j ≤ E (j + 1) := hE j (by omega)
    have hsum (a : Fin (p + 1) → ℕ) :
        value E a = value E (fun i : Fin p ↦ a i.castSucc) + a (Fin.last p) * E p := by
      rw [value, Fin.sum_univ_castSucc]
      rfl
    by_cases hlast : a (Fin.last p) = a' (Fin.last p)
    · have h := ih (a := fun i ↦ a i.castSucc) (a' := fun i ↦ a' i.castSucc) hE' (fun i ↦ ha _)
        (fun i ↦ ha' _) fun h ↦ hne (funext (Fin.lastCases hlast fun i ↦ congrFun h i))
      rw [hsum a, hsum a', hlast]
      push_cast
      rwa [add_sub_add_right_eq_sub]
    · have h₁ := two_mul_value_le (a := fun i : Fin p ↦ a i.castSucc) hE' fun i ↦ ha _
      have h₂ := two_mul_value_le (a := fun i : Fin p ↦ a' i.castSucc) hE' fun i ↦ ha' _
      have h₃ := zero_le hE'
      rw [hsum a, hsum a']
      rcases lt_or_gt_of_ne hlast with h | h
      · have h₄ := Nat.mul_le_mul_right (E p) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at h₄
        rw [abs_sub_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)
        push_cast
        zify at h₁ h₂ h₃ h₄
        linarith
      · have h₄ := Nat.mul_le_mul_right (E p) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at h₄
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)
        push_cast
        zify at h₁ h₂ h₃ h₄
        linarith

theorem value_injective (hE : ∀ j < p, (2 * w + 1) * E j ≤ E (j + 1)) (h₀ : 0 < E 0)
    (ha : ∀ i, a i ≤ w) (ha' : ∀ i, a' i ≤ w) (h : value E a = value E a') : a = a' := by
  by_contra hne
  have := le_two_mul_abs_sub hE ha ha' hne
  rw [h, sub_self, abs_zero] at this
  omega

end Value

/-! ### Points of a cube -/

variable {k m n p : ℕ} {F : Fin k → ℕ} {E : ℕ → ℕ}

/-- The sum of the steps `F i` over the digits with `u i = 1`. -/
def lift (F : Fin k → ℕ) (u : Fin k → Bool) : ℕ := ∑ i, if u i then F i else 0

theorem lift_toggle {u : Fin k → Bool} {i : Fin k} (h : u i = false) :
    lift F (toggle u i) = lift F u + F i := by
  rw [lift, lift, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add (a := i) _ _ (mem_univ i)]
  have h₁ : toggle u i i = true := by simp [toggle, h]
  rw [h₁, h]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
  refine congrArg (· + F i) (sum_congr rfl fun j hj ↦ ?_)
  rw [toggle, Function.update_of_ne (ne_of_mem_erase hj)]

theorem lift_eq_value (E : ℕ → ℕ) (z : Fin m → Bool) :
    lift (fun j : Fin m ↦ E j) z = value E fun j ↦ if z j then 1 else 0 :=
  sum_congr rfl fun j _ ↦ by cases h : z j <;> simp [h]

/-- Two different points of a cube give distant numbers if the steps grow. -/
theorem le_two_mul_abs_lift_sub (hE : ∀ j < m, 3 * E j ≤ E (j + 1)) {z z' : Fin m → Bool}
    (h : z ≠ z') : (E 0 : ℤ) ≤
      2 * |(lift (fun j : Fin m ↦ E j) z : ℤ) - lift (fun j : Fin m ↦ E j) z'| := by
  rw [lift_eq_value, lift_eq_value]
  refine le_two_mul_abs_sub (w := 1) hE (fun i ↦ ?_) (fun i ↦ ?_) fun h' ↦ h (funext fun j ↦ ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp
  · have := congrFun h' j
    cases hz : z j <;> cases hz' : z' j <;> simp_all

/-! ### The number of points with the same sum -/

/-- The largest probability of a binomial distribution. -/
theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos n.succ_pos 2)
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * ((2 * n + 1) * (2 * n + 3)) * (n.centralBinom ^ 2 * (2 * n + 1)) := by
          rw [h]
          ring
      _ ≤ 4 * (2 * n + 2) ^ 2 * 16 ^ n := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left 4 ?_) ih
          nlinarith
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

theorem centralBinom_mul_sqrt_le (n : ℕ) : (n.centralBinom : ℝ) * √(2 * n + 1) ≤ 4 ^ n := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
  exact_mod_cast centralBinom_sq_mul_le n

/-- The points of a cube with a given number of ones. -/
theorem card_ones_le (n v : ℕ) :
    #{b : Fin (2 * n) → Bool | #{a | b a = true} = v} ≤ n.centralBinom := by
  refine le_trans (card_le_card_of_injOn (t := powersetCard v univ)
    (fun b : Fin (2 * n) → Bool ↦ ({a | b a = true} : Finset _)) (fun b hb ↦ ?_)
    fun b _ b' _ h ↦ funext fun a ↦ ?_) ?_
  · exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hb).2⟩
  · have := congrArg (a ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_centralBinom v n

/-- The steps `E 0, …, E (p - 1)`, each of them `2 n` times. -/
def repeated (E : ℕ → ℕ) (p n : ℕ) (i : Fin (p * (2 * n))) : ℕ := E (finProdFinEquiv.symm i).1

theorem lift_repeated (E : ℕ → ℕ) (u : Fin (p * (2 * n)) → Bool) :
    lift (repeated E p n) u =
      value E fun i : Fin p ↦ #{a : Fin (2 * n) | u (finProdFinEquiv (i, a)) = true} := by
  rw [lift, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [repeated, Equiv.symm_apply_apply]
  rw [← sum_filter, sum_const, smul_eq_mul]

/-- **The number of points with the same sum.** -/
theorem card_lift_le (hE : ∀ j < p, (4 * n + 1) * E j ≤ E (j + 1)) (h₀ : 0 < E 0) (y : ℕ) :
    #{u | lift (repeated E p n) u = y} ≤ n.centralBinom ^ p := by
  rcases Finset.eq_empty_or_nonempty
    ({u | lift (repeated E p n) u = y} : Finset (Fin (p * (2 * n)) → Bool)) with h | ⟨u₀, hu₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  let ones (u : Fin (p * (2 * n)) → Bool) (i : Fin p) : ℕ :=
    #{a : Fin (2 * n) | u (finProdFinEquiv (i, a)) = true}
  have hle (u : Fin (p * (2 * n)) → Bool) (i : Fin p) : ones u i ≤ 2 * n :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine le_trans (card_le_card_of_injOn (t := Fintype.piFinset fun i : Fin p ↦
    ({b : Fin (2 * n) → Bool | #{a | b a = true} = ones u₀ i} : Finset _))
    (fun u i a ↦ u (finProdFinEquiv (i, a))) (fun u hu ↦ ?_) fun u _ u' _ h ↦ funext fun t ↦ ?_) ?_
  · refine Fintype.mem_piFinset.mpr fun i ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := ((mem_filter.mp hu).2.trans (mem_filter.mp hu₀).2.symm)
    rw [lift_repeated, lift_repeated] at h
    exact congrFun (value_injective (w := 2 * n) (fun j hj ↦ by
      rw [← mul_assoc]
      exact hE j hj) h₀ (hle u) (hle u₀) h) i
  · have h₁ : finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) = t :=
      finProdFinEquiv.apply_symm_apply t
    have h₂ : u (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) =
        u' (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) :=
      congrFun (congrFun h (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
    rwa [h₁] at h₂
  · rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ _ fun i _ ↦ card_ones_le n _).trans_eq (by simp)

end StatMech.Excess.Digits
