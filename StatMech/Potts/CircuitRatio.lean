module

public import StatMech.Potts.SpinScaling

/-!
# Circuit comparison for charged spin words

An inner circuit turns a local neutrality test and an arm to the exterior target into
global neutrality. An outer circuit gives the reverse implication. Positive association
makes the loss from each circuit a relative error, even for rare connection events.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.SpinMesh

/-- Geometric and one-arm inputs to the charged comparison. The two increasing circuit
events need only witness their respective implications. -/
structure CircuitRatio (M : SpinMesh) (H X J : Finset M.E → Prop) (p δ : ℝ) : Prop where
  test_mono : Monotone X
  target_mono : Monotone J
  inner : ∃ I : Finset M.E → Prop, Monotone I ∧ 1 - δ ≤ M.event 0 I ∧
    ∀ A, X A ∧ J A → I A → H A
  outer : ∃ O : Finset M.E → Prop, Monotone O ∧ 1 - δ ≤ M.event 0 O ∧
    ∀ A, H A → O A → X A ∧ J A
  nonneg : 0 ≤ p
  one_arm_lower : (1 - δ) * p * M.event 0 J ≤ M.event 0 (fun A ↦ X A ∧ J A)
  one_arm_upper : M.event 0 (fun A ↦ X A ∧ J A) ≤ (1 + δ) * p * M.event 0 J

variable {M : SpinMesh} {H X J : Finset M.E → Prop} {p δ : ℝ}

private theorem circuit_comparison {P Q : Finset M.E → Prop} (hm : Monotone P)
    (hc : ∃ C : Finset M.E → Prop, Monotone C ∧ 1 - δ ≤ M.event 0 C ∧
      ∀ A, P A → C A → Q A) :
    (1 - δ) * M.event 0 P ≤ M.event 0 Q := by
  obtain ⟨C, hC, hprob, himp⟩ := hc
  exact (mul_le_mul_of_nonneg_right hprob (M.event_nonneg 0 P)).trans
    (M.event_product hC hm (fun A c a ↦ himp A a c) 0 0)

/-- The circuit and one-arm errors combine without dividing by the target probability. -/
theorem CircuitRatio.bounds (h : M.CircuitRatio H X J p δ) (hm : Monotone H)
    (hd : 0 ≤ δ) (hs : δ ≤ 1 / 2) :
    (1 - 4 * δ) * (p * M.event 0 J) ≤ M.event 0 H ∧
      M.event 0 H ≤ (1 + 4 * δ) * (p * M.event 0 J) := by
  have hpos : 0 < 1 - δ := by linarith only [hs]
  have hprod := mul_nonneg h.nonneg (M.event_nonneg 0 J)
  have hxj : Monotone (fun A ↦ X A ∧ J A) :=
    fun _ _ hab ha ↦ ⟨h.test_mono hab ha.1, h.target_mono hab ha.2⟩
  constructor
  · calc
      _ ≤ (1 - δ) * (1 - δ) * (p * M.event 0 J) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hd, sq_nonneg δ]) hprod
      _ = (1 - δ) * ((1 - δ) * p * M.event 0 J) := by rw [mul_assoc, mul_assoc _ p]
      _ ≤ (1 - δ) * M.event 0 (fun A ↦ X A ∧ J A) :=
        mul_le_mul_of_nonneg_left h.one_arm_lower hpos.le
      _ ≤ _ := circuit_comparison hxj h.inner
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ M.event 0 (fun A ↦ X A ∧ J A) := circuit_comparison hm h.outer
      _ ≤ (1 + δ) * p * M.event 0 J := h.one_arm_upper
      _ = (1 + δ) * (p * M.event 0 J) := mul_assoc _ _ _
      _ ≤ (1 - δ) * (1 + 4 * δ) * (p * M.event 0 J) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hs)]) hprod
      _ = _ := mul_assoc _ _ _

end StatMech.ThreeState.SpinMesh
