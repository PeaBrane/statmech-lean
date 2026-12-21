module

public import StatMech.Potts.StoppedCovariance.Defs

/-!
# Ordered FK histories

The upper exploration can be conditioned on an increasing event, such as an arm.
Holley's comparison between the two laws survives this conditioning even if
positive association within the upper law fails.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Reveal

variable {E : Type*} [DecidableEq E] {H K P : Finset E → Prop}

/-- The meet respects the lower history and the join respects the upper history. -/
def OrderedHistories (H K : Finset E → Prop) : Prop :=
  ∀ A B, H A → K B → H (A ⊓ B) ∧ K (A ⊔ B)

namespace OrderedHistories

theorem root : OrderedHistories (E := E) (fun _ ↦ True) (fun _ ↦ True) :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- On the queried set `D`, every lower open answer is also an upper open answer. -/
theorem fixed (D : Finset E) {X Y : Finset E} (hXY : X ⊆ Y) :
    OrderedHistories (fun A ↦ A ∩ D = X) (fun B ↦ B ∩ D = Y) := by
  intro A B hA hB
  change (A ∩ B) ∩ D = X ∧ (A ∪ B) ∩ D = Y
  rw [inter_inter_distrib_right, union_inter_distrib_right, hA, hB]
  exact ⟨inter_eq_left.mpr hXY, union_eq_right.mpr hXY⟩

theorem closed_closed (h : OrderedHistories H K) (e : E) :
    OrderedHistories (fun A ↦ H A ∧ e ∉ A) (fun B ↦ K B ∧ e ∉ B) := by
  rintro A B ⟨hA, ha⟩ ⟨hB, hb⟩
  obtain ⟨hi, hu⟩ := h A B hA hB
  exact ⟨⟨hi, fun he ↦ ha (mem_inter.mp he).1⟩, ⟨hu, by simp [ha, hb]⟩⟩

theorem closed_open (h : OrderedHistories H K) (e : E) :
    OrderedHistories (fun A ↦ H A ∧ e ∉ A) (fun B ↦ K B ∧ e ∈ B) := by
  rintro A B ⟨hA, ha⟩ ⟨hB, hb⟩
  obtain ⟨hi, hu⟩ := h A B hA hB
  exact ⟨⟨hi, fun he ↦ ha (mem_inter.mp he).1⟩, ⟨hu, mem_union_right _ hb⟩⟩

theorem open_open (h : OrderedHistories H K) (e : E) :
    OrderedHistories (fun A ↦ H A ∧ e ∈ A) (fun B ↦ K B ∧ e ∈ B) := by
  rintro A B ⟨hA, ha⟩ ⟨hB, hb⟩
  obtain ⟨hi, hu⟩ := h A B hA hB
  exact ⟨⟨hi, mem_inter.mpr ⟨ha, hb⟩⟩, ⟨hu, mem_union_right _ hb⟩⟩

theorem and_right (h : OrderedHistories H K) (hP : Monotone P) :
    OrderedHistories H (fun B ↦ K B ∧ P B) := by
  rintro A B hA ⟨hB, hp⟩
  obtain ⟨hi, hu⟩ := h A B hA hB
  exact ⟨hi, hu, hP le_sup_right hp⟩

end OrderedHistories

variable [Fintype E] {μ ν : Weight (Finset E)}

/-- Holley's lattice condition comparing two unnormalized laws. -/
def Holley (μ ν : Weight (Finset E)) : Prop :=
  ∀ A B, μ.mass A * ν.mass B ≤ μ.mass (A ⊓ B) * ν.mass (A ⊔ B)

/-- An increasing restriction on the upper law preserves comparison with the lower law. -/
theorem Holley.condition_right (h : Holley μ ν) (hP : Monotone P) (hp : 0 < event ν P) :
    Holley μ (condition ν P hp) := by
  intro A B
  by_cases hb : P B
  · have hu : P (A ⊔ B) := hP le_sup_right hb
    simp only [condition, ite_eq_left hb, ite_eq_left hu, Weight.prob]
    rw [mul_left_comm, mul_left_comm (μ.mass (A ⊓ B))]
    exact mul_le_mul_of_nonneg_left (h A B) (inv_nonneg.mpr ν.total_pos.le)
  · exact le_trans (by simp [condition, hb])
      (mul_nonneg (μ.nonneg _) ((condition ν P hp).nonneg _))

/-- Outside the two histories the left product vanishes. Inside, both normalizing
factors are common to the two products. -/
theorem Holley.under (h : Holley μ ν) (hHK : OrderedHistories H K)
    (hH : 0 < event μ H) (hK : 0 < event ν K) :
    Holley (condition μ H hH) (condition ν K hK) := by
  intro A B
  have hr := mul_nonneg ((condition μ H hH).nonneg (A ⊓ B))
    ((condition ν K hK).nonneg (A ⊔ B))
  by_cases ha : H A
  · by_cases hb : K B
    · obtain ⟨hi, hu⟩ := hHK A B ha hb
      simp only [condition, ite_eq_left ha, ite_eq_left hb, ite_eq_left hi, ite_eq_left hu,
        Weight.prob]
      rw [mul_mul_mul_comm, mul_mul_mul_comm _ (μ.mass (A ⊓ B))]
      exact mul_le_mul_of_nonneg_left (h A B)
        (mul_nonneg (inv_nonneg.mpr μ.total_pos.le) (inv_nonneg.mpr ν.total_pos.le))
    · exact le_trans (by simp [condition, hb]) hr
  · exact le_trans (by simp [condition, ha]) hr

/-- Applies to any edge, including a repeated or adaptively chosen query. -/
theorem Holley.open_le (h : Holley μ ν) (e : E) :
    event μ (fun A ↦ e ∈ A) ≤ event ν (fun B ↦ e ∈ B) := by
  unfold event
  apply Weight.expect_holley μ ν h
  intro A B hAB
  by_cases ha : e ∈ A
  · simp [ha, show e ∈ B from hAB ha]
  · by_cases hb : e ∈ B <;> simp [ha, hb]

end StatMech.Reveal

namespace StatMech.Network

open Reveal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)
  {v w : E → ℝ} {q r : ℝ} (hv : ∀ e, 0 ≤ v e) (hvw : v ≤ w) (hr : 1 ≤ r) (hrq : r ≤ q)
  {H K P : Finset E → Prop}

/-- Zero activities allow the lower graph to omit edges of the common network. -/
theorem fk_holley :
    Holley (G.fk v hv q (zero_lt_one.trans_le (hr.trans hrq)))
      (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr)) :=
  G.fkMass_holley hv hvw hr hrq

/-- Compare the free exploration with the exploration under an increasing condition.
Both histories must have positive probability in their respective laws. -/
theorem fk_history_open_le (hHK : OrderedHistories H K) (hP : Monotone P)
    (hp : 0 < event (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr)) P)
    (hH : 0 < event (G.fk v hv q (zero_lt_one.trans_le (hr.trans hrq))) H)
    (hK : 0 < event (condition
      (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr)) P hp) K)
    (e : E) :
    event (condition _ H hH) (fun A ↦ e ∈ A) ≤ event (condition _ K hK) (fun B ↦ e ∈ B) := by
  have hc := (G.fk_holley hv hvw hr hrq).condition_right hP hp
  exact (hc.under hHK hH hK).open_le e

/-- Equivalently, impose the increasing condition jointly with the upper history.
This formulation needs only positivity of the joint event on the upper side. -/
theorem fk_joint_history_open_le (hHK : OrderedHistories H K) (hP : Monotone P)
    (hH : 0 < event (G.fk v hv q (zero_lt_one.trans_le (hr.trans hrq))) H)
    (hKP : 0 < event (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr))
      (fun B ↦ K B ∧ P B)) (e : E) :
    event (condition _ H hH) (fun A ↦ e ∈ A) ≤ event (condition _ _ hKP) (fun B ↦ e ∈ B) :=
  ((G.fk_holley hv hvw hr hrq).under (hHK.and_right hP) hH hKP).open_le e

/-- Fixed queried edges with ordered open answers. The increasing condition and
the upper answers are imposed in a single positive event. -/
theorem fk_answers_open_le (D : Finset E) {X Y : Finset E} (hXY : X ⊆ Y) (hP : Monotone P)
    (hX : 0 < event (G.fk v hv q (zero_lt_one.trans_le (hr.trans hrq))) (fun A ↦ A ∩ D = X))
    (hY : 0 < event (G.fk w (fun e ↦ (hv e).trans (hvw e)) r (zero_lt_one.trans_le hr))
      (fun B ↦ B ∩ D = Y ∧ P B)) (e : E) :
    event (condition _ _ hX) (fun A ↦ e ∈ A) ≤ event (condition _ _ hY) (fun B ↦ e ∈ B) :=
  G.fk_joint_history_open_le hv hvw hr hrq (OrderedHistories.fixed D hXY) hP hX hY e

end StatMech.Network
