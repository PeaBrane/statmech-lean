module

public import StatMech.Potts.StoppedCovariance.Split

/-! Lower covariance bounds from selected terminal histories of an adaptive
exploration. Off the successful histories, positive association pays for
discarding the conditional covariance. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Reveal.Tree

variable {E : Type*}

/-- Sum over successful leaves. The function `g` receives each entire history,
so it can assign zero to null histories before normalizing. -/
def successes : Tree E → (Finset E → Prop) → ((Finset E → Prop) → ℝ) → ℝ
  | .stop flag, H, g => if flag then g H else 0
  | .test e l r, H, g => l.successes (fun A ↦ H A ∧ e ∉ A) g +
      r.successes (fun A ↦ H A ∧ e ∈ A) g

theorem GoodFrom.cell {T : Tree E} {H R : Finset E → Prop}
    (h : T.GoodFrom H R) (hH : Cell H) : Cell R := by
  induction T generalizing H with
  | stop flag => exact (h.2 ▸ hH)
  | test e l r il ir =>
    exact h.elim (fun hl ↦ il hl (hH.closed e)) (fun hr ↦ ir hr (hH.opened e))

theorem Good.cell {T : Tree E} {R : Finset E → Prop} (h : T.Good R) : Cell R :=
  GoodFrom.cell h (by intro _ _ _ _; simp)

variable [Fintype E] {μ : Weight (Finset E)} {P Q H : Finset E → Prop}

private theorem successes_le (T : Tree E) (hl : LatticeLaw μ) (hH : Cell H)
    (hP : Monotone P) (hQ : Monotone Q) (R : Finset E → Prop) (k : ℝ) (hk : 0 ≤ k) :
    T.successes H (fun B ↦ contribution μ B P Q + k * joint μ B R) ≤
      contribution μ H P Q + k * joint μ H R := by
  induction T generalizing H with
  | stop flag =>
    cases flag
    · exact add_nonneg (contribution_nonneg hl hH hP hQ) (mul_nonneg hk (event_nonneg μ _))
    · exact le_rfl
  | test e l r il ir =>
    refine (add_le_add (il (hH.closed e)) (ir (hH.opened e))).trans ?_
    rw [split_joint μ H R e, mul_add, add_add_add_comm]
    exact add_le_add_left (split_contribution hl hH hP hQ e) _

private theorem joint_success (μ : Weight (Finset E)) (H : Finset E → Prop)
    (e : E) (l r : Tree E) :
    joint μ H (test e l r).success =
      joint μ (fun A ↦ H A ∧ e ∉ A) l.success + joint μ (fun A ↦ H A ∧ e ∈ A) r.success := by
  unfold joint
  rw [event_sum, event_sum, event_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases he : e ∈ A <;> simp [success, he]

private theorem le_successes (T : Tree E) (R : Finset E → Prop) (k c : ℝ)
    (hl : ∀ B, T.GoodFrom H B → ∀ h : 0 < event μ B,
      c ≤ cov (condition μ B h) P Q + k * event (condition μ B h) R) :
    c * joint μ H T.success ≤
      T.successes H (fun B ↦ contribution μ B P Q + k * joint μ B R) := by
  induction T generalizing H with
  | stop flag =>
    cases flag
    · simp [successes, success, joint, event_sum]
    · simp only [successes, success, ite_true, joint, and_true]
      rcases (event_nonneg μ H).eq_or_lt with he | he
      · rw [contribution_zero μ he.symm, show event μ (fun A ↦ H A ∧ R A) = 0 from
          joint_zero μ he.symm R, ← he]
        simp
      have h := mul_le_mul_of_nonneg_left (hl H ⟨rfl, rfl⟩ he) he.le
      rw [mul_add, ← contribution_eq μ he, condition_event, mul_left_comm (event μ H) k,
        mul_div_cancel₀ _ he.ne', mul_comm (event μ H) c] at h
      exact h
  | test e l r il ir =>
    rw [joint_success, mul_add, successes]
    exact add_le_add (il fun B hb ↦ hl B (.inl hb)) (ir fun B hb ↦ hl B (.inr hb))

/-- Lower bound by the sum of history masses times the conditional
covariances, for any FKG lattice law. -/
theorem stopped (T : Tree E) (hl : LatticeLaw μ) (hP : Monotone P) (hQ : Monotone Q) :
    T.successes (fun _ ↦ True) (fun B ↦ contribution μ B P Q) ≤ cov μ P Q := by
  have h := T.successes_le hl (H := fun _ ↦ True) (by intro _ _ _ _; simp) hP hQ
    (fun _ ↦ False) 0 le_rfl
  have h₁ : event μ (fun _ ↦ True) = 1 := by simp [event]
  simpa only [contribution, cov, joint, zero_mul, add_zero, true_and, h₁, div_one] using h

/-- A nonnegative multiple of an auxiliary event can be carried along
with the conditional covariance. No lower estimate is needed at failed leaves. -/
theorem stopped_add (T : Tree E) (hl : LatticeLaw μ) (hP : Monotone P) (hQ : Monotone Q)
    (R : Finset E → Prop) (k : ℝ) (hk : 0 ≤ k) (c : ℝ)
    (h : ∀ B, T.Good B → ∀ hb : 0 < event μ B,
      c ≤ cov (condition μ B hb) P Q + k * event (condition μ B hb) R) :
    c * event μ T.success ≤ cov μ P Q + k * event μ R := by
  have hs := (T.le_successes (H := fun _ ↦ True) R k c h).trans
    (T.successes_le hl (by intro _ _ _ _; simp) hP hQ R k hk)
  have h₁ : event μ (fun _ ↦ True) = 1 := by simp [event]
  simpa only [contribution, cov, joint, true_and, h₁, div_one] using hs

end StatMech.Reveal.Tree

namespace StatMech.ThreeState.SpinMesh
variable (M : SpinMesh) (T : Reveal.Tree M.E) {P Q : Finset M.E → Prop}

/-- Every successful query history of positive mass gives another FKG law. -/
theorem history_latticeLaw {H : Finset M.E → Prop} (hH : T.Good H) (h : 0 < M.event 0 H) :
    Reveal.LatticeLaw (M.history H h) := by
  have hl : Reveal.LatticeLaw (M.net.fk M.v M.nonneg 3 (by norm_num)) :=
    M.net.fkMass_fkg M.nonneg (by norm_num : (1:ℝ) ≤ 3)
  exact hl.under hH.cell _

/-- An adaptive FK reveal with favorable histories and a nonnegative remainder. -/
theorem covariance_stopped_add (hP : Monotone P) (hQ : Monotone Q)
    (R : Finset M.E → Prop) (k : ℝ) (hk : 0 ≤ k) (c : ℝ)
    (hl : ∀ H, T.Good H → ∀ h : 0 < M.event 0 H,
      c ≤ Reveal.cov (M.history H h) P Q + k * Reveal.event (M.history H h) R) :
    c * M.event 0 T.success ≤ M.covariance P Q + k * M.event 0 R := by
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  have hf : Reveal.LatticeLaw μ := M.net.fkMass_fkg M.nonneg (by norm_num : (1:ℝ) ≤ 3)
  have he (S : Finset M.E → Prop) : M.event 0 S = Reveal.event μ S := by
    simp only [event, pow_zero, one_mul]; rfl
  simp only [covariance, he]
  exact T.stopped_add hf hP hQ R k hk c (fun H hH h ↦ hl H hH (by rwa [he]))

theorem covariance_stopped (hP : Monotone P) (hQ : Monotone Q) (c : ℝ)
    (hl : ∀ H, T.Good H → ∀ h : 0 < M.event 0 H, c ≤ Reveal.cov (M.history H h) P Q) :
    c * M.event 0 T.success ≤ M.covariance P Q := by
  simpa only [zero_mul, add_zero] using
    M.covariance_stopped_add T hP hQ P 0 le_rfl c
      (fun H hH h ↦ by simpa only [zero_mul, add_zero] using hl H hH h)

end StatMech.ThreeState.SpinMesh
