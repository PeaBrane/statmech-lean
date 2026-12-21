module

public import StatMech.Potts.StoppedCovariance.Split
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Contraction of conditional responses under an adaptive reveal. The reference law
chooses the tree path. Other laws can have different history spaces and larger conditional
open probabilities. Their responses agree at each successful reference leaf. -/
@[expose] public section
noncomputable section

open Classical Finset
namespace StatMech.Reveal

/-- At a state (typically a history), a test splits the response into its two conditional
means. A child of probability zero may have an arbitrary response. -/
structure ResponseLaw (E S : Type*) where
  response : S → ℝ
  prob : S → E → ℝ
  child : S → E → Bool → S
  prob_nonneg (s : S) (e : E) : 0 ≤ prob s e
  prob_le_one (s : S) (e : E) : prob s e ≤ 1
  split (s : S) (e : E) :
    response s = prob s e * response (child s e true) + (1 - prob s e) * response (child s e false)

variable {E : Type*} [Fintype E] (μ : Weight (Finset E)) (H P : Finset E → Prop)

/-- Open probability given the history, with value zero on a null history. -/
def openProb (e : E) : ℝ := event μ (fun A ↦ H A ∧ e ∈ A) / event μ H

private theorem mass_mul_ratio :
    event μ H * (joint μ H P / event μ H) = joint μ H P := by
  by_cases h : event μ H = 0
  · rw [joint_zero μ h, h, zero_mul]
  exact mul_div_cancel₀ _ h

theorem mass_mul_openProb (e : E) :
    event μ H * openProb μ H e = event μ (fun A ↦ H A ∧ e ∈ A) :=
  mass_mul_ratio μ H (fun A ↦ e ∈ A)

theorem mass_mul_compl_openProb (e : E) :
    event μ H * (1 - openProb μ H e) = event μ (fun A ↦ H A ∧ e ∉ A) := by
  have h := split_joint μ H (fun _ ↦ True) e
  simp only [joint, and_true] at h
  rw [mul_sub, mul_one, mass_mul_openProb, h, add_sub_cancel_right]

theorem openProb_nonneg (e : E) : 0 ≤ openProb μ H e :=
  div_nonneg (event_nonneg μ _) (event_nonneg μ _)

theorem openProb_le_one (e : E) : openProb μ H e ≤ 1 := by
  rcases (event_nonneg μ H).eq_or_lt with h | h
  · simp [openProb, ← h]
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right
    ((mass_mul_compl_openProb μ H e).symm ▸ event_nonneg μ _) h

variable {μ H P} in
/-- Imposing an increasing event raises the conditional open probability. Apply FKG
on the history before imposing the event. The event itself need not be a cell. -/
theorem openProb_le_after_condition (hl : LatticeLaw μ) (hH : Cell H) (h : 0 < event μ H)
    (hm : Monotone P) (hp : 0 < joint μ H P) (e : E) :
    openProb μ H e ≤ openProb μ (fun A ↦ H A ∧ P A) e := by
  have ho : Monotone fun A : Finset E ↦ e ∈ A := fun _ _ h he ↦ h he
  have hc := (hl.under hH h).cov_nonneg hm ho
  rw [cov, sub_nonneg, condition_event, condition_event, condition_event,
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right h] at hc
  unfold joint at hp
  rw [openProb, openProb, le_div_iff₀ hp, mul_comm]
  simpa only [and_assoc] using hc

/-- Conditional event probabilities form a response law. Null histories are extended by
zero. At positive histories the ratio is exactly `condition_event`. -/
def ResponseLaw.ofEvent (P : Finset E → Prop) : ResponseLaw E (Finset E → Prop) where
  response H := joint μ H P / event μ H
  prob := openProb μ
  child H e b := if b then fun A ↦ H A ∧ e ∈ A else fun A ↦ H A ∧ e ∉ A
  prob_nonneg := openProb_nonneg μ
  prob_le_one := openProb_le_one μ
  split H e := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : event μ H = 0
    · have hc : event μ (fun A ↦ H A ∧ e ∉ A) = 0 := joint_zero μ h _
      simp [openProb, hc, h]
    apply mul_left_cancel₀ h
    rw [mul_add, ← mul_assoc, ← mul_assoc, mass_mul_openProb, mass_mul_compl_openProb,
      mass_mul_ratio, mass_mul_ratio, mass_mul_ratio, split_joint μ H P e, add_comm]

namespace Tree

variable {S S' : Type*} (g : (Finset E → Prop) → ℝ) (a b : ℝ)

/-- A common successful value `g H` for each reference history, with fallback value `a`.
Using both endpoints of the failure interval gives the two bounds. -/
def endpoint : Tree E → (Finset E → Prop) → ℝ
  | .stop flag, H => if flag then g H else a
  | .test e l r, H =>
      openProb μ H e * endpoint r (fun A ↦ H A ∧ e ∈ A) +
      (1 - openProb μ H e) * endpoint l (fun A ↦ H A ∧ e ∉ A)

/-- At a test, the reference opens with probability `q` and the other law with probability
`p ≥ q`. The excess `p - q` pairs an actual open answer with a reference closed answer.
Only positive parts require further compatibility. In particular `p = 1` needs no actual
closed child. -/
def Compatible (L : ResponseLaw E S) : Tree E → (Finset E → Prop) → S → Prop
  | .stop flag, H, s =>
      if flag then L.response s = g H else L.response s ∈ Set.Icc a b
  | .test e l r, H, s =>
      let q := openProb μ H e
      let p := L.prob s e
      q ≤ p ∧
      (0 < q → Compatible L r (fun A ↦ H A ∧ e ∈ A) (L.child s e true)) ∧
      (q < p → Compatible L l (fun A ↦ H A ∧ e ∉ A) (L.child s e true)) ∧
      (p < 1 → Compatible L l (fun A ↦ H A ∧ e ∉ A) (L.child s e false))

private theorem weighted_bounds {w x a b : ℝ} (hw : 0 ≤ w)
    (hx : 0 < w → x ∈ Set.Icc a b) : w * a ≤ w * x ∧ w * x ≤ w * b := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  exact ⟨mul_le_mul_of_nonneg_left (hx h).1 hw, mul_le_mul_of_nonneg_left (hx h).2 hw⟩

variable {μ H g a b} {L : ResponseLaw E S} {s : S} {T : Tree E}

theorem Compatible.mem_endpoint (h : T.Compatible μ g a b L H s) :
    L.response s ∈ Set.Icc (T.endpoint μ g a H) (T.endpoint μ g b H) := by
  induction T generalizing H s with
  | stop flag =>
    cases flag <;> simp only [Compatible, endpoint, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact h
    exact ⟨h.ge, h.le⟩
  | test e l r il ir =>
    obtain ⟨hp, ho, he, hc⟩ := h
    have ro := weighted_bounds (openProb_nonneg μ H e) (fun hq ↦ ir (ho hq))
    have lo := weighted_bounds (sub_nonneg.mpr hp) (fun hq ↦ il (he (sub_pos.mp hq)))
    have lc := weighted_bounds (sub_nonneg.mpr (L.prob_le_one s e))
      (fun hq ↦ il (hc (sub_pos.mp hq)))
    rw [L.split s e, endpoint, endpoint]
    constructor
    · linear_combination ro.1 + lo.1 + lc.1
    · linear_combination ro.2 + lo.2 + lc.2

variable (T μ g a b)

/-- Probability that the reference exploration reaches a failed leaf. -/
def failureProbability : ℝ := event μ (fun A ↦ ¬ T.success A)

theorem failureProbability_eq : T.failureProbability μ = 1 - event μ T.success := by
  rw [eq_sub_iff_add_eq, failureProbability, event_sum, event_sum, ← sum_add_distrib,
    ← μ.sum_prob]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases hs : T.success A <;> simp [hs]

private theorem joint_failure (H : Finset E → Prop) (e : E) (l r : Tree E) :
    joint μ H (fun A ↦ ¬ (test e l r).success A) =
      joint μ (fun A ↦ H A ∧ e ∉ A) (fun A ↦ ¬ l.success A) +
      joint μ (fun A ↦ H A ∧ e ∈ A) (fun A ↦ ¬ r.success A) := by
  unfold joint
  rw [event_sum, event_sum, event_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases he : e ∈ A <;> simp [success, he]

private theorem mass_mul_width (H : Finset E → Prop) :
    event μ H * (T.endpoint μ g b H - T.endpoint μ g a H) =
      joint μ H (fun A ↦ ¬ T.success A) * (b - a) := by
  induction T generalizing H with
  | stop flag => cases flag <;> simp [endpoint, success, joint, event_sum]
  | test e l r il ir =>
    rw [endpoint, endpoint, joint_failure, add_mul, ← il, ← ir,
      ← mass_mul_compl_openProb μ H e, ← mass_mul_openProb μ H e]
    ring

theorem endpoint_width :
    T.endpoint μ g b (fun _ ↦ True) - T.endpoint μ g a (fun _ ↦ True) =
      T.failureProbability μ * (b - a) := by
  have ht : event μ (fun _ ↦ True) = 1 := by simp [event]
  simpa only [ht, one_mul, joint, true_and, failureProbability] using
    T.mass_mul_width μ g a b (fun _ ↦ True)

variable {T μ g a b}

/-- The two actual laws can live on different state spaces. They need only share the
reference tree, its law and the successful values and failure interval. -/
theorem response_diameter_le {L' : ResponseLaw E S'} {s' : S'}
    (h : T.Compatible μ g a b L (fun _ ↦ True) s)
    (h' : T.Compatible μ g a b L' (fun _ ↦ True) s') :
    |L.response s - L'.response s'| ≤ T.failureProbability μ * (b - a) := by
  rw [← T.endpoint_width μ g a b]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_sub h.mem_endpoint.2 h'.mem_endpoint.1, sub_le_sub h'.mem_endpoint.2 h.mem_endpoint.1⟩

/-- A reference success probability of at least `η` contracts the failure diameter. -/
theorem response_contraction {L' : ResponseLaw E S'} {s' : S'} {η : ℝ}
    (h : T.Compatible μ g a b L (fun _ ↦ True) s)
    (h' : T.Compatible μ g a b L' (fun _ ↦ True) s')
    (hab : a ≤ b) (hs : η ≤ event μ T.success) :
    |L.response s - L'.response s'| ≤ (1 - η) * (b - a) := by
  apply (response_diameter_le h h').trans
  rw [failureProbability_eq]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hs _) (sub_nonneg.mpr hab)

/-- Event responses under two different conditioning events of positive probability. -/
theorem conditional_diameter_le {ν ν' : Weight (Finset E)} {H' P P' : Finset E → Prop}
    (hH : 0 < event ν H) (hH' : 0 < event ν' H')
    (h : T.Compatible μ g a b (ResponseLaw.ofEvent ν P) (fun _ ↦ True) H)
    (h' : T.Compatible μ g a b (ResponseLaw.ofEvent ν' P') (fun _ ↦ True) H') :
    |event (condition ν H hH) P - event (condition ν' H' hH') P'| ≤
      T.failureProbability μ * (b - a) := by
  rw [condition_event, condition_event]
  exact response_diameter_le h h'

end Tree
end StatMech.Reveal
