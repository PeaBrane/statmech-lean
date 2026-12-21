module

public import StatMech.CMR.SequentialForcing
import StatMech.Potts.TerminalResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost of sequential forcing

Multiply the conditional probability of the remaining pins by the expected remaining
cost. At a pin the two factors cancel the cost of forcing its answer. At other sites
both factors split with the same weights. A deterministic upper bound on the change in
the conditional pin probability then gives a quadratic charge in the exponent.
-/
@[expose] public section
noncomputable section
open Classical Finset Real

namespace StatMech.CMR.SequentialForcing
open Reveal

private theorem pinRatio_factor_le {q u v B : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hub : u ≤ exp (2 * B) * v) :
    (q * u + (1 - q) * v) * (q / u + (1 - q) / v) ≤ exp (B ^ 2) := by
  have hu := hv.trans_le hvu
  have hr := div_pos hu hv
  let b := log (u / v) / 2
  have hb : 0 ≤ b := div_nonneg (log_nonneg ((one_le_div hv).mpr hvu)) zero_le_two
  have hbB : b ≤ B := by
    have h := (log_le_iff_le_exp hr).mpr ((div_le_iff₀ hv).mpr hub)
    unfold b
    linarith
  have hcosh : cosh (2 * b) = (u / v + v / u) / 2 := by
    rw [show 2 * b = log (u / v) by unfold b; ring, cosh_eq, exp_neg, exp_log hr, inv_div]
  have hq : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  calc
    _ = 1 + q * (1 - q) * ((u - v) ^ 2 / (u * v)) := by field_simp; ring
    _ ≤ 1 + 1 / 4 * ((u - v) ^ 2 / (u * v)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hq
        (div_nonneg (sq_nonneg _) (mul_pos hu hv).le)) _
    _ = (1 + (u / v + v / u) / 2) / 2 := by field_simp; ring
    _ = cosh b ^ 2 := by
      rw [← hcosh, cosh_two_mul]
      linarith only [cosh_sq_sub_sinh_sq b]
    _ ≤ exp (b ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (cosh_pos b).le (cosh_le_exp_half_sq b) 2
    _ = exp (b ^ 2) := by rw [sq (exp _), ← exp_add, add_halves]
    _ ≤ exp (B ^ 2) := exp_le_exp.mpr (pow_le_pow_left₀ hb hbB 2)

private theorem mix_cost_le {q u v c d B T : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hub : u ≤ exp (2 * B) * v) (hT : 0 ≤ T)
    (hc : u * c ≤ T) (hd : v * d ≤ T) :
    (q * u + (1 - q) * v) * (q * c + (1 - q) * d) ≤ exp (B ^ 2) * T := by
  rcases hv.eq_or_lt with he | hv
  · subst v
    have hu := le_antisymm (hub.trans_eq (mul_zero _)) hvu
    simpa [hu] using mul_nonneg (exp_pos (B ^ 2)).le hT
  have hu := hv.trans_le hvu
  have hc' := (le_div_iff₀ hu).mpr ((mul_comm c u).trans_le hc)
  have hd' := (le_div_iff₀ hv).mpr ((mul_comm d v).trans_le hd)
  have hqv := sub_nonneg.mpr hq'
  calc
    _ ≤ (q * u + (1 - q) * v) * (q * (T / u) + (1 - q) * (T / v)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc' hq)
        (mul_le_mul_of_nonneg_left hd' hqv))
        (add_nonneg (mul_nonneg hq hu.le) (mul_nonneg hqv hv.le))
    _ = (q * u + (1 - q) * v) * (q / u + (1 - q) / v) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pinRatio_factor_le hv hvu hub) hT

variable {E : Type*} [Fintype E] [DecidableEq E] {μ : Weight (Finset E)}
  {A : Finset E} {l : List E} {H : Finset E → Prop} {i : E} {B : E → ℝ}

/-- Probability that the pins queried by `l` are all plus, given history `H`. -/
def conditionalPins (μ : Weight (Finset E)) (A : Finset E) (l : List E)
    (H : Finset E → Prop) : ℝ :=
  joint μ H (fun X ↦ ∀ j ∈ l, j ∈ A → j ∈ X) / event μ H

/-- Deterministic bounds on the effect of each unpinned answer on future pins.
Only histories consistent with the earlier pins are visited. At a split with both
answers possible, the plus answer raises the probability by at most `exp (2 * B i)`.
The lower comparison follows from the lattice condition. -/
def PinRatioBound (μ : Weight (Finset E)) (A : Finset E) (B : E → ℝ) :
    List E → (Finset E → Prop) → Prop
  | [], _ => True
  | i :: l, H =>
    PinRatioBound μ A B l (fun X ↦ H X ∧ i ∈ X) ∧
    (i ∉ A →
      PinRatioBound μ A B l (fun X ↦ H X ∧ i ∉ X) ∧
      (0 < event μ (fun X ↦ H X ∧ i ∈ X) → 0 < event μ (fun X ↦ H X ∧ i ∉ X) →
        conditionalPins μ A l (fun X ↦ H X ∧ i ∈ X) ≤
          exp (2 * B i) * conditionalPins μ A l (fun X ↦ H X ∧ i ∉ X)))

theorem conditionalPins_mono (h : Holley μ μ) (ho : OrderedHistories H H)
    (hp : 0 < event μ (fun X ↦ H X ∧ i ∈ X)) (hm : 0 < event μ (fun X ↦ H X ∧ i ∉ X))
    (A : Finset E) (l : List E) :
    conditionalPins μ A l (fun X ↦ H X ∧ i ∉ X) ≤
      conditionalPins μ A l (fun X ↦ H X ∧ i ∈ X) := by
  have hP : Monotone (fun X : Finset E ↦ ∀ j ∈ l, j ∈ A → j ∈ X) :=
    fun _ _ hXY hX j hj ha ↦ hXY (hX j hj ha)
  have hs := (h.under (ho.closed_open i) hm hp).event_le hP
  rw [condition_event, condition_event] at hs
  exact hs

omit [DecidableEq E] in
theorem conditionalPins_of_pin (hi : i ∈ A) :
    conditionalPins μ A (i :: l) H =
      openProb μ H i * conditionalPins μ A l (fun X ↦ H X ∧ i ∈ X) := by
  have hs := (ResponseLaw.ofEvent μ (fun X ↦ ∀ j ∈ i :: l, j ∈ A → j ∈ X)).split H i
  have hz : event μ (fun X ↦ (H X ∧ i ∉ X) ∧ ∀ j ∈ i :: l, j ∈ A → j ∈ X) = 0 := by
    have hfalse : (fun X ↦ (H X ∧ i ∉ X) ∧ ∀ j ∈ i :: l, j ∈ A → j ∈ X) =
        (fun _ ↦ False) := by
      ext X
      exact iff_false_intro fun hx ↦ hx.1.2 (hx.2 i (by simp) hi)
    rw [hfalse]
    simp [event]
  simp only [ResponseLaw.ofEvent, Bool.false_eq_true, ↓reduceIte, joint, hz,
    zero_div, mul_zero, add_zero] at hs
  simpa [conditionalPins, joint, hi, and_assoc] using hs

omit [DecidableEq E] in
theorem conditionalPins_of_not_pin (hi : i ∉ A) :
    conditionalPins μ A (i :: l) H =
      openProb μ H i * conditionalPins μ A l (fun X ↦ H X ∧ i ∈ X) +
      (1 - openProb μ H i) * conditionalPins μ A l (fun X ↦ H X ∧ i ∉ X) := by
  simpa [conditionalPins, ResponseLaw.ofEvent, hi] using
    (ResponseLaw.ofEvent μ (fun X ↦ ∀ j ∈ l, j ∈ A → j ∈ X)).split H i

/-- The product of the remaining all-plus probability and the remaining second-moment
cost grows by at most a factor `exp (B i ^ 2)` at each unpinned query. -/
theorem conditionalPins_mul_cost_le (h : Holley μ μ) (hl : l.Nodup)
    (ho : OrderedHistories H H) (hr : PinRatioBound μ A B l H) :
    conditionalPins μ A l H * cost μ A A l H ≤ exp (∑ i ∈ l.toFinset \ A, B i ^ 2) := by
  induction l generalizing H with
  | nil =>
    by_cases hz : event μ H = 0
    · simp [conditionalPins, cost, hz]
    simp [conditionalPins, cost, joint, hz]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨hp, hm⟩ := hr
    have hplus := ih ht (ho.open_open i) hp
    rw [List.toFinset_cons, cost]
    by_cases ha : i ∈ A
    · rw [insert_sdiff_of_mem _ ha, conditionalPins_of_pin ha]
      simp only [ha, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
      by_cases hq : openProb μ H i = 0
      · simp [hq, (exp_pos _).le]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hq, one_mul]
      exact hplus
    obtain ⟨hm', hratio⟩ := hm ha
    have hminus := ih ht (ho.closed_closed i) hm'
    have hin : i ∉ l.toFinset \ A := by simp [hi]
    rw [insert_sdiff_of_notMem _ ha, sum_insert hin, exp_add, conditionalPins_of_not_pin ha]
    simp only [ha, ↓reduceIte, one_mul]
    have htail := le_mul_of_one_le_left (exp_pos (∑ j ∈ l.toFinset \ A, B j ^ 2)).le
      (one_le_exp (sq_nonneg (B i)))
    rcases (openProb_nonneg μ H i).eq_or_lt with hq | hq
    · simpa [← hq] using hminus.trans htail
    rcases (openProb_le_one μ H i).eq_or_lt with hq' | hq'
    · simpa [hq'] using hplus.trans htail
    have hH : 0 < event μ H := by
      refine (event_nonneg μ _).lt_of_ne fun he ↦ ?_
      simp [openProb, ← he] at hq
    have hp' : 0 < event μ (fun X ↦ H X ∧ i ∈ X) := by
      rw [← mass_mul_openProb]
      exact mul_pos hH hq
    have hn : 0 < event μ (fun X ↦ H X ∧ i ∉ X) := by
      rw [← mass_mul_compl_openProb]
      exact mul_pos hH (sub_pos.mpr hq')
    exact mix_cost_le hq.le hq'.le (div_nonneg (event_nonneg μ _) hn.le)
      (conditionalPins_mono h ho hp' hn A l) (hratio hp' hn) (exp_pos _).le hplus hminus

omit [DecidableEq E] in
theorem conditionalPins_root (hall : ∀ i ∈ A, i ∈ l) :
    conditionalPins μ A l (fun _ ↦ True) = event μ (fun X ↦ A ⊆ X) := by
  have heq : (fun X : Finset E ↦ ∀ j ∈ l, j ∈ A → j ∈ X) = (fun X ↦ A ⊆ X) := by
    ext X
    exact ⟨fun hh j hj ↦ hh j (hall j hj) hj, fun hh _ _ hj ↦ hh hj⟩
  rw [conditionalPins, heq, joint, show event μ (fun _ ↦ True) = 1 by simp [event], div_one]
  simp only [true_and]

/-- The second moment relative to the original law. -/
theorem expect_sq_le_exp_of_pinRatioBound (hμ : ∀ X, 0 < μ.mass X) (h : Holley μ μ)
    (hl : l.Nodup) (hall : ∀ i ∈ A, i ∈ l) (hr : PinRatioBound μ A B l (fun _ ↦ True)) :
    μ.expect (fun X ↦ density μ l A X ^ 2) ≤
      (event μ (fun X ↦ A ⊆ X))⁻¹ * exp (∑ i ∈ l.toFinset \ A, B i ^ 2) := by
  have hc := conditionalPins_mul_cost_le h hl OrderedHistories.root hr
  rw [conditionalPins_root hall] at hc
  rw [le_inv_mul_iff₀ (pins_pos hμ A)]
  simpa only [sq, expect_mul_eq_cost hμ hl, union_idempotent, inter_self] using hc

/-- The likelihood ratio of sequential forcing relative to conditioning on all pins
has second moment bounded solely by the unpinned queries. -/
theorem pinned_ratio_sq_le_exp (hμ : ∀ X, 0 < μ.mass X) (h : Holley μ μ) (hl : l.Nodup)
    (hall : ∀ i ∈ A, i ∈ l) (hr : PinRatioBound μ A B l (fun _ ↦ True)) :
    (pinned hμ A).expect (fun X ↦ ((law hμ hl A).prob X / (pinned hμ A).prob X) ^ 2) ≤
      exp (∑ i ∈ l.toFinset \ A, B i ^ 2) := by
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (pins_pos hμ A))
  rw [← expect_sq_eq_pinned hμ hl A hall]
  exact expect_sq_le_exp_of_pinRatioBound hμ h hl hall hr

/-- Pinning the common sites of two density tests costs the inverse of their all-plus
probability and an exponential correction from the other queries. The list need only
cover the common pins. -/
theorem expect_mul_le_exp_of_pinRatioBound (hμ : ∀ X, 0 < μ.mass X) (h : Holley μ μ)
    (hl : l.Nodup) (A C : Finset E) (hall : ∀ i ∈ A ∩ C, i ∈ l)
    (hr : PinRatioBound μ (A ∩ C) B l (fun _ ↦ True)) :
    μ.expect (fun X ↦ density μ l A X * density μ l C X) ≤
      (event μ (fun X ↦ A ∩ C ⊆ X))⁻¹ * exp (∑ i ∈ l.toFinset \ (A ∩ C), B i ^ 2) :=
  (expect_mul_le_inter_sq hμ hl h A C).trans
    (expect_sq_le_exp_of_pinRatioBound hμ h hl hall hr)

end StatMech.CMR.SequentialForcing
