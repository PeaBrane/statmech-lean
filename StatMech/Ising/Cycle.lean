module

public import StatMech.Ising.Expansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Bridge invariance and strict sign sensitivity on cycles. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tilt

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {t v : E → ℝ} {e : E}

/-- A surviving term in the expansion cannot use a bridge. -/
theorem nonbridge_of_spinSum_ne_zero {A : Finset E} (hA : spinSum G A ≠ 0) (he : e ∈ A) :
    nonbridge G e := by
  by_contra h
  let tag := fun b ↦ decide (G.block (univ.erase e) (G.src e) = b)
  let σ := fun x ↦ tag (G.block (univ.erase e) x)
  have hs : σ (G.src e) = true := decide_eq_true (show G.Linked _ _ _ from rfl)
  have hd : σ (G.dst e) = false := decide_eq_false h
  have hσ : G.Compatible (univ.erase e) σ :=
    fun _ hi ↦ congrArg tag (G.edge_linked _ hi)
  have hp : (∏ i ∈ A, sign (σ (G.src i) ^^ σ (G.dst i))) = 1 :=
    xor_eq_one_of_sum_ne_zero _ (spinChar_xor G A) hA σ
  rw [prod_eq_single_of_mem e he] at hp
  · norm_num [hs, hd, sign] at hp
  intro i _ hne
  rw [hσ i (mem_erase.mpr ⟨hne, mem_univ _⟩), Bool.xor_self]
  rfl

/-- Changing only bridge parameters leaves every sign likelihood invariant. -/
theorem likelihood_eq_of_not_changesCycle (htv : t ≤ v) (h : ¬ changesCycle G t v) :
    likelihood G v = likelihood G t := by
  funext J
  rw [likelihood_expansion, likelihood_expansion]
  apply sum_congr rfl
  intro A _
  by_cases hA : spinSum G A = 0
  · simp [hA]
  have heq : ∏ i ∈ A, v i = ∏ i ∈ A, t i := by
    apply prod_congr rfl
    intro i hi
    exact (eq_of_le_of_not_lt (htv i) fun hlt ↦
      h ⟨i, hlt, nonbridge_of_spinSum_ne_zero G hA hi⟩).symm
  rw [heq]

private theorem coin_one (b : Bool) : coin 1 b = if b = false then 1 else 0 := by
  cases b <;> norm_num [coin, sign]

private theorem one_flip_lt (he : nonbridge G e) :
    likelihood G (fun _ ↦ 1) (fun i ↦ decide (i = e)) <
      likelihood G (fun _ ↦ 1) (fun _ ↦ false) := by
  -- At unit bias, the flipped instance has no satisfying spin assignment.
  simp only [likelihood, coin_one, prod_boole]
  have hbad (σ : V → Bool) :
      ¬∀ i ∈ (univ : Finset E), satisfaction G (fun i ↦ decide (i = e)) σ i = false := by
    intro h
    have hσ : G.Compatible (univ.erase e) σ := by
      intro i hi
      have hne := (mem_erase.mp hi).1
      have hi' := h i (mem_univ i)
      simpa [satisfaction, hne] using hi'
    have hs := G.eq_of_compatible _ hσ he
    have hc := h e (mem_univ _)
    simp [satisfaction, hs] at hc
  simp only [ite_eq_right (hbad _), sum_const_zero]
  refine sum_pos' (fun _ _ ↦ by split <;> simp) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  simp [satisfaction]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem prod_flip (A : Finset E) :
    (∏ i ∈ A, sign (decide (i = e))) = if e ∈ A then -1 else 1 := by
  by_cases h : e ∈ A
  · rw [ite_eq_left h, prod_eq_single_of_mem e h]
    · simp [sign]
    intro i _ hne
    simp [hne, sign]
  rw [ite_eq_right h]
  apply prod_eq_one
  intro i hi
  have hne : i ≠ e := fun heq ↦ h (heq ▸ hi)
  simp [hne, sign]

/-- A nonbridge occurs in a positive term of the high-temperature expansion. -/
theorem exists_spinSum_pos (he : nonbridge G e) :
    ∃ A : Finset E, e ∈ A ∧ 0 < spinSum G A := by
  by_contra h
  have hlt := one_flip_lt G he
  rw [likelihood_expansion, likelihood_expansion] at hlt
  apply hlt.ne
  apply sum_congr rfl
  intro A _
  rw [prod_flip]
  by_cases hA : e ∈ A
  · have hz := eq_of_le_of_not_lt (spinSum_nonneg G A) fun hp ↦ h ⟨A, hA, hp⟩
    simp [← hz]
  simp [hA, sign]

/-- Flipping the sign of a single nonbridge strictly lowers the likelihood when all
edge biases are positive. -/
theorem likelihood_flip_lt (ht : ∀ i, 0 < t i) (he : nonbridge G e) :
    likelihood G t (fun i ↦ decide (i = e)) < likelihood G t (fun _ ↦ false) := by
  rw [likelihood_expansion, likelihood_expansion]
  have hpos (A : Finset E) : 0 < ∏ i ∈ A, t i := prod_pos fun i _ ↦ ht i
  refine sum_lt_sum (fun A _ ↦ ?_) ?_
  · apply mul_le_mul_of_nonneg_left
    · rw [prod_flip]
      simp only [show sign false = 1 from rfl, prod_const_one]
      split <;> norm_num
    exact div_nonneg (mul_nonneg (hpos A).le (spinSum_nonneg G A)) (by positivity)
  obtain ⟨A, hA, hp⟩ := exists_spinSum_pos G he
  refine ⟨A, mem_univ _, ?_⟩
  apply mul_lt_mul_of_pos_left _ (div_pos (mul_pos (hpos A) hp) (by positivity))
  rw [prod_flip, ite_eq_left hA]
  norm_num [sign]

end StatMech.Tilt
