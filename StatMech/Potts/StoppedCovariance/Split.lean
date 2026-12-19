module

public import StatMech.Potts.StoppedCovariance.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditioning an FKG law on a history preserves association. A single
binary refinement can therefore only decrease the mean conditional covariance
of two increasing events. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Reveal

variable {E : Type*} [Fintype E] (μ : Weight (Finset E)) {P Q H : Finset E → Prop}

/-- A support stable under the two lattice operations. -/
def Cell (H : Finset E → Prop) : Prop :=
  ∀ A B, H A → H B → H (A ⊓ B) ∧ H (A ⊔ B)

def LatticeLaw (μ : Weight (Finset E)) : Prop :=
  ∀ A B, μ.mass A * μ.mass B ≤ μ.mass (A ⊓ B) * μ.mass (A ⊔ B)

omit [Fintype E] in
theorem Cell.closed (hH : Cell H) (e : E) : Cell (fun A ↦ H A ∧ e ∉ A) := by
  rintro A B ⟨hA, ha⟩ ⟨hB, hb⟩
  obtain ⟨hi, hu⟩ := hH A B hA hB
  exact ⟨⟨hi, fun he ↦ ha (mem_inter.mp he).1⟩, ⟨hu, by simp [ha, hb]⟩⟩

omit [Fintype E] in
theorem Cell.opened (hH : Cell H) (e : E) : Cell (fun A ↦ H A ∧ e ∈ A) := by
  rintro A B ⟨hA, ha⟩ ⟨hB, hb⟩
  obtain ⟨hi, hu⟩ := hH A B hA hB
  exact ⟨⟨hi, mem_inter.mpr ⟨ha, hb⟩⟩, ⟨hu, mem_union_left _ ha⟩⟩

variable {μ} in
theorem LatticeLaw.under (hl : LatticeLaw μ) (hH : Cell H) (h : 0 < event μ H) :
    LatticeLaw (condition μ H h) := by
  intro A B
  have hr := mul_nonneg ((condition μ H h).nonneg (A ⊓ B))
    ((condition μ H h).nonneg (A ⊔ B))
  by_cases ha : H A
  · by_cases hb : H B
    · obtain ⟨hi, hu⟩ := hH A B ha hb
      simp only [condition, ite_eq_left ha, ite_eq_left hb, ite_eq_left hi, ite_eq_left hu,
        Weight.prob]
      rw [mul_mul_mul_comm, mul_mul_mul_comm _ (μ.mass (A ⊓ B))]
      exact mul_le_mul_of_nonneg_left (hl A B) (mul_self_nonneg _)
    · exact le_trans (by simp [condition, hb]) hr
  · exact le_trans (by simp [condition, ha]) hr

omit [Fintype E] in
private theorem indicator_mono (hP : Monotone P) :
    Monotone fun A ↦ if P A then (1 : ℝ) else 0 := by
  intro A B h
  by_cases ha : P A
  · simp [ha, hP h ha]
  · simp only [ite_eq_right ha]; split <;> norm_num

variable {μ} in
theorem LatticeLaw.cov_nonneg (hl : LatticeLaw μ) (hP : Monotone P) (hQ : Monotone Q) :
    0 ≤ cov μ P Q := by
  refine sub_nonneg.mpr ((μ.expect_fkg hl (indicator_mono hP) (indicator_mono hQ)).trans_eq ?_)
  apply congrArg μ.expect
  funext A
  by_cases hp : P A <;> simp [hp]

theorem event_nonneg (H : Finset E → Prop) : 0 ≤ event μ H := by
  rw [event_sum]
  apply sum_nonneg
  intro A _
  split
  · exact μ.prob_nonneg A
  exact le_rfl

/-- Joint mass of a history and an event. -/
def joint (H P : Finset E → Prop) := event μ (fun A ↦ H A ∧ P A)

private theorem joint_le (H P : Finset E → Prop) : joint μ H P ≤ event μ H := by
  refine μ.expect_mono ?_
  intro A
  by_cases ha : H A <;> by_cases hp : P A <;> simp [ha, hp]

theorem joint_zero (h : event μ H = 0) (P : Finset E → Prop) : joint μ H P = 0 :=
  le_antisymm ((joint_le μ H P).trans_eq h) (event_nonneg μ _)

private theorem split_total (H : Finset E → Prop) (e : E) :
    event μ H = event μ (fun A ↦ H A ∧ e ∉ A) + event μ (fun A ↦ H A ∧ e ∈ A) := by
  rw [event_sum, event_sum, event_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases he : e ∈ A <;> simp [he]

theorem split_joint (H P : Finset E → Prop) (e : E) :
    joint μ H P = joint μ (fun A ↦ H A ∧ e ∉ A) P + joint μ (fun A ↦ H A ∧ e ∈ A) P := by
  unfold joint
  rw [split_total μ (fun A ↦ H A ∧ P A) e]
  simp only [and_assoc, and_left_comm, and_comm]

/-- History mass times its conditional covariance, defined on null branches as well. -/
def contribution (H P Q : Finset E → Prop) : ℝ :=
  joint μ H (fun A ↦ P A ∧ Q A) - joint μ H P * joint μ H Q / event μ H

theorem contribution_zero (h : event μ H = 0) (P Q : Finset E → Prop) :
    contribution μ H P Q = 0 := by
  simp [contribution, joint_zero μ h, h]

theorem contribution_eq (h : 0 < event μ H) (P Q : Finset E → Prop) :
    contribution μ H P Q = event μ H * cov (condition μ H h) P Q := by
  simp only [contribution, cov, condition_event, joint]
  field_simp

variable {μ}
theorem contribution_nonneg (hl : LatticeLaw μ) (hH : Cell H)
    (hP : Monotone P) (hQ : Monotone Q) : 0 ≤ contribution μ H P Q := by
  rcases (event_nonneg μ H).eq_or_lt with h | h
  · rw [contribution_zero μ h.symm]
  rw [contribution_eq μ h]
  exact mul_nonneg h.le ((hl.under hH h).cov_nonneg hP hQ)

/-- Nonnegative cross-multiplied difference between the open and closed
conditional means. In this form neither child must have positive mass. -/
theorem branch_mono (hl : LatticeLaw μ) (hH : Cell H) (hP : Monotone P) (e : E) :
    joint μ (fun A ↦ H A ∧ e ∉ A) P * event μ (fun A ↦ H A ∧ e ∈ A) ≤
      joint μ (fun A ↦ H A ∧ e ∈ A) P * event μ (fun A ↦ H A ∧ e ∉ A) := by
  have ho : Monotone fun A : Finset E ↦ e ∈ A := fun _ _ h he ↦ h he
  have h := contribution_nonneg hl hH ho hP
  rcases (event_nonneg μ H).eq_or_lt with hz | hz
  · have h₀ : event μ (fun A ↦ H A ∧ e ∉ A) = 0 := joint_zero μ hz.symm _
    have h₁ : event μ (fun A ↦ H A ∧ e ∈ A) = 0 := joint_zero μ hz.symm _
    rw [h₀, h₁, mul_zero, mul_zero]
  have ht := (div_le_iff₀ hz).mp (sub_nonneg.mp h)
  rw [split_joint μ H P e, split_total μ H e] at ht
  simp only [joint, and_assoc] at ht ⊢
  linarith

private theorem split_products {x y a b m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h₀ : m = 0 → x = 0 ∧ a = 0) (h₁ : n = 0 → y = 0 ∧ b = 0)
    (hx : x * n ≤ y * m) (ha : a * n ≤ b * m) :
    (x + y) * (a + b) / (m + n) ≤ x * a / m + y * b / n := by
  rcases hm.eq_or_lt with he | hm
  · subst m
    simp [(h₀ rfl).1, (h₀ rfl).2]
  rcases hn.eq_or_lt with he | hn
  · subst n
    simp [(h₁ rfl).1, (h₁ rfl).2]
  apply sub_nonneg.mp
  have h : x * a / m + y * b / n - (x + y) * (a + b) / (m + n) =
      (y * m - x * n) * (b * m - a * n) / (m * n * (m + n)) := by
    field_simp
    ring
  rw [h]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)) (by positivity)

/-- The covariance lost on revealing one edge is nonnegative. -/
theorem split_contribution (hl : LatticeLaw μ) (hH : Cell H)
    (hP : Monotone P) (hQ : Monotone Q) (e : E) :
    contribution μ (fun A ↦ H A ∧ e ∉ A) P Q + contribution μ (fun A ↦ H A ∧ e ∈ A) P Q ≤
      contribution μ H P Q := by
  have h := split_products (event_nonneg μ _) (event_nonneg μ _)
    (fun h ↦ ⟨joint_zero μ h P, joint_zero μ h Q⟩) (fun h ↦ ⟨joint_zero μ h P, joint_zero μ h Q⟩)
    (branch_mono hl hH hP e) (branch_mono hl hH hQ e)
  unfold contribution
  rw [split_joint μ H (fun A ↦ P A ∧ Q A) e, split_joint μ H P e,
    split_joint μ H Q e, split_total μ H e]
  linarith

end StatMech.Reveal
