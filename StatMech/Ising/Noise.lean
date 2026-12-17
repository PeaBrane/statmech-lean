module

public import StatMech.Ising.Binary
public import StatMech.Ising.Jensen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Real partition tilts for binary disorder. Independent noise multiplies the likelihood
parameters edge by edge. Two equal steps carry the probe parameters back to the original ones. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) {t v : E → ℝ} {n : ℝ}

/-- Independent binary noise with one correlation parameter per edge. -/
def noise (r : E → ℝ) (J L : E → Bool) : ℝ := ∏ e, coin (r e) (J e ^^ L e)

private theorem coin_nn {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (b : Bool) : 0 ≤ coin a b := by
  cases b <;> simp [coin, sign] <;> linarith

private theorem coin_pos_false {a : ℝ} (ha : 0 ≤ a) : 0 < coin a false := by
  simp [coin, sign]
  linarith

private theorem coin_pos_lt_one {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (b : Bool) :
    0 < coin a b := by
  cases b <;> simp [coin, sign] <;> linarith

private theorem coin_sum (a : ℝ) (b : Bool) : ∑ c, coin a (b ^^ c) = 1 := by
  cases b <;> simp [coin, sign] <;> ring

theorem noise_kernel {r : E → ℝ} (h0 : ∀ e, 0 ≤ r e) (h1 : ∀ e, r e ≤ 1) :
    Kernel (noise r) where
  nonneg J L := prod_nonneg fun e _ ↦ coin_nn (h0 e) (h1 e) _
  symm J L := by simp only [noise, Bool.xor_comm]
  row J := by
    unfold noise
    rw [← Fintype.prod_sum (κ := fun _ : E ↦ Bool) (fun e b ↦ coin (r e) (J e ^^ b))]
    simp only [coin_sum, prod_const_one]

private theorem coin_convolve (a b : ℝ) (j s : Bool) :
    ∑ l, coin a (j ^^ l) * coin b (l ^^ s) = coin (a * b) (j ^^ s) := by
  cases j <;> cases s <;> simp [coin, sign] <;> ring

theorem step_likelihood (r v : E → ℝ) (J : E → Bool) :
    step (noise r) (likelihood G v) J = likelihood G (fun e ↦ r e * v e) J := by
  simp only [step, likelihood, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [noise, satisfaction, ← prod_mul_distrib]
  let f (e : E) (b : Bool) := coin (r e) (J e ^^ b) *
    coin (v e) (b ^^ (σ (G.src e) ^^ σ (G.dst e)))
  change ∑ L : E → Bool, ∏ e, f e (L e) = _
  rw [← Fintype.prod_sum (κ := fun _ : E ↦ Bool) f]
  exact prod_congr rfl fun e _ ↦ coin_convolve (r e) (v e) (J e) (σ (G.src e) ^^ σ (G.dst e))

theorem sum_likelihood (v : E → ℝ) :
    ∑ J, likelihood G v J = (Fintype.card (V → Bool) : ℝ) := by
  unfold likelihood
  rw [sum_comm]
  have h (σ : V → Bool) : ∑ J, ∏ e, coin (v e) (satisfaction G J σ e) = 1 := by
    simp only [satisfaction]
    rw [← Fintype.prod_sum (κ := fun _ : E ↦ Bool) (fun e b ↦
      coin (v e) (b ^^ (σ (G.src e) ^^ σ (G.dst e))))]
    refine prod_eq_one fun e _ ↦ ?_
    simpa only [Bool.xor_comm] using coin_sum (v e) (σ (G.src e) ^^ σ (G.dst e))
  simp [h]

theorem real_one (t v : E → ℝ) :
    ∑ J, likelihood G v J * likelihood G t J ^ ((1 : ℝ) - 1) =
      ∑ J, likelihood G t J ^ (1 : ℝ) := by
  simp only [sub_self, rpow_zero, mul_one, rpow_one, sum_likelihood]

theorem step_step_likelihood (ht : ∀ e, 0 < t e) (htv : t ≤ v) :
    let S := noise (fun e ↦ √(t e / v e))
    step S (step S (likelihood G v)) = likelihood G t := by
  dsimp only
  let r := fun e ↦ √(t e / v e)
  have hrv : (fun e ↦ r e * (r e * v e)) = t := by
    funext e
    have hp := (ht e).trans_le (htv e)
    rw [← mul_assoc, mul_self_sqrt (div_nonneg (ht e).le hp.le), div_mul_cancel₀ _ hp.ne']
  rw [funext (step_likelihood G r v), funext (step_likelihood G r _), hrv]

omit [DecidableEq E] in
theorem likelihood_nonneg (h0 : ∀ e, 0 ≤ v e) (h1 : ∀ e, v e ≤ 1) (J : E → Bool) :
    0 ≤ likelihood G v J := by
  exact sum_nonneg fun _ _ ↦ prod_nonneg fun e _ ↦ coin_nn (h0 e) (h1 e) _

omit [DecidableEq E] in
theorem likelihood_pos (h0 : ∀ e, 0 ≤ v e) (h1 : ∀ e, v e < 1) (J : E → Bool) :
    0 < likelihood G v J := by
  exact sum_pos (fun _ _ ↦ prod_pos fun e _ ↦ coin_pos_lt_one (h0 e) (h1 e) _) univ_nonempty

omit [DecidableEq E] in
theorem likelihood_pos_false (h0 : ∀ e, 0 ≤ v e) (h1 : ∀ e, v e ≤ 1) :
    0 < likelihood G v (fun _ ↦ false) := by
  refine sum_pos' (fun _ _ ↦ prod_nonneg fun e _ ↦ coin_nn (h0 e) (h1 e) _)
    ⟨fun _ ↦ false, mem_univ _, ?_⟩
  exact prod_pos fun e _ ↦ coin_pos_false (h0 e)

private theorem noise_flip_pos {r : E → ℝ} (h0 : ∀ e, 0 ≤ r e) {e : E} (he : r e < 1) :
    0 < noise r (fun _ ↦ false) (fun i ↦ decide (i = e)) := by
  refine prod_pos fun i _ ↦ ?_
  by_cases hi : i = e
  · subst i
    exact coin_pos_lt_one (h0 e) he _
  simp only [hi, decide_false, Bool.false_xor]
  exact coin_pos_false (h0 i)

private theorem sqrt_ratio_lt_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    √(a / b) < 1 := by
  exact lt_of_not_ge fun h ↦ (div_lt_one (ha.trans hab) |>.mpr hab).not_ge (one_le_sqrt.mp h)

private theorem midpoint_lt_one {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hab : a ≤ b) (hb : b ≤ 1) : √(a / b) * b < 1 := by
  rcases hab.eq_or_lt with rfl | h
  · simpa only [div_self ha.ne', sqrt_one, one_mul] using ha'
  exact (mul_lt_mul_of_pos_right (sqrt_ratio_lt_one ha h) (ha.trans h)).trans_le
    (by simpa only [one_mul] using hb)

private theorem noise_inputs (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1)
    (htv : t ≤ v) (hv : ∀ e, v e ≤ 1) :
    let S := noise (fun e ↦ √(t e / v e))
    Kernel S ∧ (∀ J, 0 ≤ likelihood G v J) ∧
      (∀ J, 0 < step S (likelihood G v) J) ∧
      step S (step S (likelihood G v)) = likelihood G t := by
  have hv0 (e : E) := (ht e).trans_le (htv e)
  refine ⟨noise_kernel (fun _ ↦ sqrt_nonneg _) (fun e ↦ sqrt_le_one.mpr
    ((div_le_one (hv0 e)).mpr (htv e))), likelihood_nonneg G (fun e ↦ (hv0 e).le) hv, ?_, ?_⟩
  · intro J
    rw [step_likelihood]
    exact likelihood_pos G (fun e ↦ mul_nonneg (sqrt_nonneg _) (hv0 e).le)
      (fun e ↦ midpoint_lt_one (ht e) (ht1 e) (htv e) (hv e)) J
  · exact step_step_likelihood G ht htv

private theorem noise_varying (ht : ∀ e, 0 < t e) (htv : t ≤ v) (hv : ∀ e, v e ≤ 1)
    (hvar : ∃ e, t e < v e ∧
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun _ ↦ false) ≠
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun i ↦ decide (i = e))) :
    let S := noise (fun e ↦ √(t e / v e))
    ∃ x y z, 0 < likelihood G v x ∧ 0 < S x y ∧ 0 < S x z ∧
      step S (likelihood G v) y ≠ step S (likelihood G v) z := by
  obtain ⟨e, he, hne⟩ := hvar
  refine ⟨fun _ ↦ false, fun _ ↦ false, fun i ↦ decide (i = e),
    likelihood_pos_false G (fun i ↦ (ht i).le.trans (htv i)) hv, ?_,
    noise_flip_pos (fun _ ↦ sqrt_nonneg _) (sqrt_ratio_lt_one (ht e) he), ?_⟩
  · exact prod_pos fun _ _ ↦ coin_pos_false (sqrt_nonneg _)
  simpa only [step_likelihood] using hne

theorem real_lower (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1) (htv : t ≤ v) (hv : ∀ e, v e ≤ 1)
    (hn : n ∈ Set.Icc (0 : ℝ) 1) :
    ∑ J, likelihood G v J * likelihood G t J ^ (n - 1) ≤ ∑ J, likelihood G t J ^ n := by
  obtain ⟨hS, hf, hg, hu⟩ := noise_inputs G ht ht1 htv hv
  simpa only [hu] using hS.tilt_le hf hg hn

theorem real_upper (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1) (htv : t ≤ v) (hv : ∀ e, v e ≤ 1)
    (hn : n ∈ Set.Icc (1 : ℝ) 2) :
    ∑ J, likelihood G t J ^ n ≤ ∑ J, likelihood G v J * likelihood G t J ^ (n - 1) := by
  obtain ⟨hS, hf, hg, hu⟩ := noise_inputs G ht ht1 htv hv
  simpa only [hu] using hS.le_tilt hf hg hn

theorem real_lower_strict (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1) (htv : t ≤ v)
    (hv : ∀ e, v e ≤ 1) (hn : n ∈ Set.Ico (0 : ℝ) 1)
    (hvar : ∃ e, t e < v e ∧
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun _ ↦ false) ≠
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun i ↦ decide (i = e))) :
    ∑ J, likelihood G v J * likelihood G t J ^ (n - 1) < ∑ J, likelihood G t J ^ n := by
  obtain ⟨hS, hf, hg, hu⟩ := noise_inputs G ht ht1 htv hv
  simpa only [hu] using hS.tilt_lt hf hg hn (noise_varying G ht htv hv hvar)

theorem real_upper_strict (ht : ∀ e, 0 < t e) (ht1 : ∀ e, t e < 1) (htv : t ≤ v)
    (hv : ∀ e, v e ≤ 1) (hn : n ∈ Set.Ioc (1 : ℝ) 2)
    (hvar : ∃ e, t e < v e ∧
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun _ ↦ false) ≠
      likelihood G (fun i ↦ √(t i / v i) * v i) (fun i ↦ decide (i = e))) :
    ∑ J, likelihood G t J ^ n < ∑ J, likelihood G v J * likelihood G t J ^ (n - 1) := by
  obtain ⟨hS, hf, hg, hu⟩ := noise_inputs G ht ht1 htv hv
  simpa only [hu] using hS.lt_tilt hf hg hn (noise_varying G ht htv hv hvar)

end StatMech.Tilt
