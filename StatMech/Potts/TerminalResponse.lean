module

public import StatMech.Potts.OrderedResponse

/-!
# Bounding a failed exploration by two fixed boundary laws

Drop the arm requirement down to its necessary outer part H, retaining
the revealed history. A local gluing event G suffices to restore the arm.
The outer history can be arbitrarily rare. Its mass cancels.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Reveal

variable {E : Type*} [DecidableEq E]

/-- The two edge sets need not coincide. One can close far away edges below
and wire at a nearer scale above. -/
def shutEdges (D A : Finset E) : Prop := A ∩ D = ∅

def openEdges (D A : Finset E) : Prop := D ⊆ A

/-- Necessary outer event H, with the exact revealed answers included.
Opening edges away from the far boundary preserves it. If far ⊆ near,
the event is unchanged by changing edges outside near. -/
def OuterPart (far near : Finset E) (H : Finset E → Prop) : Prop :=
  (∀ A B, H A → shutEdges far B → H (A ∪ B)) ∧
  (∀ A B, H A → openEdges near B → H (A ∩ B))

variable {far near : Finset E} {H K P G : Finset E → Prop}

theorem OuterPart.ordered (h : OuterPart far near H) :
    OrderedHistories (shutEdges far) H ∧ OrderedHistories H (openEdges near) := by
  constructor
  · intro A B ha hb
    constructor
    · change (A ∩ B) ∩ far = ∅
      rw [inter_right_comm, show A ∩ far = ∅ from ha, empty_inter]
    · rw [sup_comm]
      exact h.1 B A hb ha
  · intro A B ha hb
    exact ⟨h.2 A B ha hb, fun _ he ↦ mem_union_right _ (hb he)⟩

variable [Fintype E] {μ ν : Weight (Finset E)}

theorem Holley.event_le (h : Holley μ ν) (hp : Monotone P) : event μ P ≤ event ν P := by
  apply Weight.expect_holley μ ν h
  intro A B hab
  by_cases ha : P A
  · simp [ha, hp hab ha]
  simp only [ite_eq_right ha]
  split <;> norm_num

omit [DecidableEq E] in
private theorem event_imp (h : ∀ A, H A → K A) : event μ H ≤ event μ K := by
  apply μ.expect_mono
  intro A
  by_cases ha : H A
  · simp [ha, h A ha]
  simp only [ite_eq_right ha]
  split <;> norm_num

/-- A fixed estimate with the near exterior open above and the far exterior
closed below. Neither reference law is conditioned on a target arm. -/
structure Reference (μ : Weight (Finset E)) (b : ℝ) where
  far : Finset E
  near : Finset E
  necessary : Finset E → Prop
  glue : Finset E → Prop
  increasing : Monotone necessary
  gluing : Monotone glue
  free : 0 < event μ (shutEdges far)
  wired : 0 < event μ (openEdges near)
  bound : event (condition μ (openEdges near) wired) necessary ≤
    b * event (condition μ (shutEdges far) free) glue

namespace Reference

variable {b : ℝ} (R : Reference μ b)

/-- The outer event can depend on the history. Both local tests are fixed. -/
def Covers (J K : Finset E → Prop) : Prop :=
  ∃ H, OuterPart R.far R.near H ∧ (∀ A, J A → H A ∧ R.necessary A) ∧
    (∀ A, H A → R.glue A → K A)

variable {R} {J : Finset E → Prop}

theorem Covers.bound (hc : R.Covers J K) (h : Holley μ μ) (hb : 0 ≤ b) :
    event μ J ≤ b * event μ K := by
  obtain ⟨H, ho, hn, hg⟩ := hc
  have hu : event μ J ≤ joint μ H R.necessary := event_imp hn
  rcases (event_nonneg μ H).eq_or_lt with hz | hh
  · exact hu.trans ((joint_zero μ hz.symm _).trans_le (mul_nonneg hb (event_nonneg μ K)))
  have h₁ := (h.under ho.ordered.1 R.free hh).event_le R.gluing
  have h₂ := (h.under ho.ordered.2 hh R.wired).event_le R.increasing
  have hbnd := h₂.trans (R.bound.trans (mul_le_mul_of_nonneg_left h₁ hb))
  rw [condition_event, condition_event, ← mul_div_assoc, div_le_div_iff_of_pos_right hh] at hbnd
  exact hu.trans (hbnd.trans (mul_le_mul_of_nonneg_left
    (event_imp fun A ha ↦ hg A ha.1 ha.2) hb))

theorem Covers.terminal_response (hc : R.Covers (fun A ↦ K A ∧ P A) K)
    (h : Holley μ μ) (hb : 0 ≤ b) (hk : 0 < event μ K) :
    joint μ K P / event μ K ∈ Set.Icc 0 b :=
  ⟨div_nonneg (event_nonneg μ _) hk.le, (div_le_iff₀ hk).mpr (hc.bound h hb)⟩

theorem Covers.root_response (hc : R.Covers K (fun A ↦ K A ∧ P A))
    (h : Holley μ μ) (hb : 0 ≤ b) (hk : 0 < event μ K) :
    1 ≤ b * (joint μ K P / event μ K) := by
  rw [← mul_div_assoc, le_div_iff₀ hk, one_mul]
  exact hc.bound h hb

end Reference
end StatMech.Reveal
