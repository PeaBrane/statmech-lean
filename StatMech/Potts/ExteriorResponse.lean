module

public import StatMech.Potts.CircuitLoss
public import StatMech.Potts.OrderedResponse

/-!
# From ordered exploration leaves to the marked FK circuit step

An exact exterior history need not be increasing. Condition the reference box on
closing every exterior edge. Its support and the target history are ordered under
meet and join. This allows comparison after fixing even the closed answers.
-/
@[expose] public section
noncomputable section
open Classical

namespace StatMech.Reveal.Tree

variable {E : Type*} [Fintype E] {μ ν ν' : Weight (Finset E)}
  {P Q : Finset E → Prop} {T : Tree E} {g : (Finset E → Prop) → ℝ} {a b : ℝ}

/-- Compare two laws already conditioned on their exterior answers and target arms. -/
theorem event_gap [d : DecidableEq E] (h : Holley μ ν) (h' : Holley μ ν')
    (l : T.LeafControl μ ν g a b P (fun _ ↦ True) (fun _ ↦ True))
    (l' : T.LeafControl μ ν' g a b Q (fun _ ↦ True) (fun _ ↦ True)) :
    |event ν P - event ν' Q| ≤ T.failureProbability μ * (b - a) := by
  have one (w : Weight (Finset E)) : event w (fun _ ↦ True) = 1 := by simp [event]
  have pos (w : Weight (Finset E)) : 0 < event w (fun _ ↦ True) := by rw [one]; exact one_pos
  have he : d = (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst d
  have hgap := response_diameter_le
    (l.compatible h OrderedHistories.root (pos μ) (pos ν))
    (l'.compatible h' OrderedHistories.root (pos μ) (pos ν'))
  simpa only [ResponseLaw.ofEvent, joint, true_and, one, div_one] using hgap

end StatMech.Reveal.Tree

namespace StatMech.ThreeState.SquareBox
open Reveal SpinExhaustion

def squareFK (m : ℕ) : Weight (Finset (Edge m)) :=
  (net m).fk (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt_nonneg _) 3 (by norm_num)

variable {m n k : ℕ} {B : Setoid (Fin n)} {p : Fin n → ℤ × ℤ} {r : Fin n → ℝ}
  {i j : Fin n} {outside D : Finset (Edge m)}

theorem squareFK_event (k : ℕ) (P : Finset (Edge m) → Prop) :
    (unscaled k m).event 0 P = event (squareFK m) P := by
  unfold SpinMesh.event
  rw [pow_zero, one_mul]
  rfl

def shut (outside A : Finset (Edge m)) : Prop := A ∩ outside = ∅

theorem shut_pos (outside : Finset (Edge m)) : 0 < event (squareFK m) (shut outside) := by
  rw [event_sum]
  apply Finset.sum_pos'
  · intro A _
    split
    · exact Weight.prob_nonneg _ _
    · exact le_rfl
  refine ⟨∅, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left (by simp [shut]), Weight.prob]
  apply mul_pos (inv_pos.mpr (squareFK m).total_pos)
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num))
    (pow_pos (by norm_num) _)

def shutLaw (outside : Finset (Edge m)) :=
  condition (squareFK m) (shut outside) (shut_pos outside)

/-- Conditioning the closed-exterior reference itself on a positive increasing
arm event is one admissible way to choose the calibration law. -/
theorem shutLaw_arm {J : Finset (Edge m) → Prop} (hj : Monotone J)
    (hp : 0 < event (shutLaw outside) J) :
    Holley (shutLaw outside) (condition (shutLaw outside) J hp) := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  exact (h.under (OrderedHistories.fixed outside (Finset.empty_subset ∅))
    (shut_pos outside) (shut_pos outside)).condition_right hj hp

/-- Replace the eligible representatives by their entire exterior clusters.
This uses the exact exterior answers, including every closed edge. -/
theorem targetHistory_saturated (A : Finset (Edge m)) :
    targetHistory k B p r i j outside D A ↔
      A ∩ outside = D ∧ ∃ y : Vertex m, stageRequirement k p r i.val i y ∧
        ∃ w : Vertex m, (net m).Linked A y w ∧
          ∃ z ∈ farTarget k B p r i j D, (net m).Linked D w z := by
  constructor
  · rintro ⟨h, y, hy, z, hz, hl⟩
    exact ⟨h, y, hy, z, hl, z, hz, rfl⟩
  rintro ⟨h, y, hy, w, hw, z, hz, hl⟩
  have hsub : D ⊆ A := h ▸ Finset.inter_subset_left
  exact ⟨h, y, hy, z, hz, Eq.trans hw ((net m).linked_mono _ hsub hl)⟩

theorem target_ordered :
    OrderedHistories (shut outside) (targetHistory k B p r i j outside D) := by
  apply (OrderedHistories.fixed outside (Finset.empty_subset D)).and_right
  rintro A A' h ⟨y, hy, z, hz, hl⟩
  exact ⟨y, hy, z, hz, (net m).linked_mono A h hl⟩

theorem target_holley (hD : 0 < event (squareFK m) (targetHistory k B p r i j outside D)) :
    Holley (shutLaw outside) (condition (squareFK m) _ hD) := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  exact h.under target_ordered (shut_pos outside) hD

/-- A single reference response θ can be used on every exterior history.
The reference response law ν must itself dominate the closed-exterior law in
Holley's order. The exploration and leaf bounds may depend on the answers. -/
theorem exteriorHit_of_leaves {X Y : Finset (Edge m) → Prop} {ε : ℝ}
    (hj : j ≠ i) (hb : B j i)
    (h : (unscaled k m).CircuitSandwich (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) X
      (exteriorHit k B p r i i.val outside) (exteriorHit k B p r i (i.val + 1) outside) ε)
    {ν : Weight (Finset (Edge m))} (href : Holley (shutLaw outside) ν)
    (leaves : ∀ D, ∀ hD : 0 < event (squareFK m) (targetHistory k B p r i j outside D),
      ∃ (T : Reveal.Tree (Edge m)) (g : (Finset (Edge m) → Prop) → ℝ) (a b : ℝ),
        T.LeafControl (shutLaw outside) (condition (squareFK m) _ hD) g a b X
          (fun _ ↦ True) (fun _ ↦ True) ∧
        T.LeafControl (shutLaw outside) ν g a b Y (fun _ ↦ True) (fun _ ↦ True) ∧
        T.failureProbability (shutLaw outside) * (b - a) ≤ ε * event ν Y) :
    (unscaled k m).CircuitStep (hitStageEvent k B p r i.val m)
      (hitStageEvent k B p r (i.val + 1) m) (event ν Y) ε := by
  apply exteriorHit_of_responses hj hb h
  intro D H hD
  rw [squareFK_event] at hD
  obtain ⟨T, g, a, b, ht, ht', he⟩ := leaves D hD
  have hgap := (Reveal.Tree.event_gap (target_holley hD) href ht ht').trans he
  rw [condition_event] at hgap
  have hval : (unscaled k m).event 0 (fun A ↦ X A ∧ H A) =
      event (squareFK m) (fun A ↦ H A ∧ X A) := by
    refine (squareFK_event k (fun A ↦ X A ∧ H A)).trans ?_
    exact congrArg (event (squareFK m)) (funext fun _ ↦ propext and_comm)
  rw [← squareFK_event k H, ← hval] at hgap
  exact hgap

end StatMech.ThreeState.SquareBox
