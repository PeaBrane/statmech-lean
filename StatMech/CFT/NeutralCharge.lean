module

public import StatMech.CFT.Multiplicity

/-!
# Color rotation on the three-state primary spaces

Rotation of a spin state and equivariance of one more spin insertion determine
the charge of the pair. Equivariance of the primary cut transports that law to
the projected vectors, including the neutral vector omitted by the rank argument.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.Generation

/-- The individual spin character. The equal pair has the opposite charge. -/
def spinColor (a : Bool) := spinRotation (if a then 10 else -10)

theorem spinColor_mul (a b : Bool) :
    spinColor a * spinColor b = if a = b then colorPhase a else 1 := by
  have hz : spinRotation 0 = 1 := by simp [spinRotation]
  unfold spinColor colorPhase
  rw [← spinRotation_add]
  by_cases h : a = b
  · rw [ite_eq_left h, spinRotation_eq_iff]
    subst b
    cases a <;> decide
  · rw [ite_eq_right h, ← hz, spinRotation_eq_iff]
    cases a <;> cases b <;> first | contradiction | decide

theorem colorPhase_ne_one (a : Bool) : colorPhase a ≠ 1 := by
  have hz : spinRotation 0 = 1 := by simp [spinRotation]
  rw [← hz, colorPhase, ne_eq, spinRotation_eq_iff]
  cases a <;> decide

/-- A first spin and the operation of inserting a second spin in an outer annulus.
Only their transformation under a single color rotation is required. -/
structure SpinColors (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  rotate : Module.End ℂ H
  spin : Bool → H
  insert : Bool → Module.End ℂ H
  initial : ∀ a, rotate (spin a) = spinColor a • spin a
  step : ∀ b x, rotate (insert b x) = spinColor b • insert b (rotate x)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {T : SpinTower H}

theorem SpinColors.pair (A : SpinColors H) (a b : Bool) :
    A.rotate (A.insert b (A.spin a)) =
      (if a = b then colorPhase a else 1) • A.insert b (A.spin a) := by
  rw [A.step, A.initial, map_smul, smul_smul, mul_comm, spinColor_mul]

namespace PairDictionary
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {O : Orbit} {i j : Fin 6} {D : PairDictionary O i j M}

/-- The cut intertwines rotation and recovers the pair coefficients up to
coordinate normalizations. No charge condition on the neutral vector is imposed. -/
structure Cut.Equivariant (C : D.Cut T) (A : SpinColors H) : Prop where
  rotate : ∀ x, D.rotation (C.project x) = C.project (A.rotate x)
  pair : ∀ a b, ∃ c : ℂ, D.vector (a, b) = c • C.project (A.insert b (A.spin a))

theorem Cut.Equivariant.color {C : D.Cut T} {A : SpinColors H} (h : C.Equivariant A)
    (a b : Bool) :
    D.rotation (D.vector (a, b)) = (if a = b then colorPhase a else 1) • D.vector (a, b) := by
  obtain ⟨c, hc⟩ := h.pair a b
  rw [hc, map_smul, h.rotate, A.pair, map_smul, smul_comm]

/-- Once the neutral vector is fixed, rotation is the identity on its entire
primary space, since both orders span that same line. -/
theorem neutral_rotation (hT : T.V 2 = ⊤) (hp : D.Projects T) (hn : NeutralLabel i j)
    (hfix : D.rotation (D.vector (false, true)) = D.vector (false, true)) :
    D.rotation = LinearMap.id := by
  have hs := D.spans hT hp
  rw [D.span_neutral hn] at hs
  ext x
  have hx : x ∈ Submodule.span ℂ {D.vector (false, true)} := by rw [hs]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hfix]
  rfl

theorem Cut.Equivariant.neutral {C : D.Cut T} {A : SpinColors H}
    (h : C.Equivariant A) (hT : T.V 2 = ⊤) (hn : NeutralLabel i j) :
    D.rotation = LinearMap.id := by
  apply neutral_rotation hT (C.projects D) hn
  simpa using h.color false true

/-- There is no color-invariant part on either charged diagonal. -/
theorem no_fixed_charged (hT : T.V 2 = ⊤) (hp : D.Projects T) (hc : ChargedLabel i j) :
    D.rotation.eigenspace 1 = ⊥ := by
  have hs : ⊤ ≤ ⨆ μ, ⨆ _ : μ ≠ (1 : ℂ), D.rotation.eigenspace μ := by
    rw [← D.spans hT hp, D.span_charged hc]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    have hle : D.rotation.eigenspace (colorPhase a) ≤
        ⨆ μ, ⨆ _ : μ ≠ (1 : ℂ), D.rotation.eigenspace μ :=
      le_iSup_of_le (colorPhase a) (le_iSup_of_le (colorPhase_ne_one a) le_rfl)
    exact hle (Module.End.mem_eigenspace_iff.mpr (D.color a))
  exact bot_unique ((D.rotation.eigenspaces_iSupIndep 1) le_rfl (le_top.trans hs))

theorem Cut.Equivariant.dimensions {C : D.Cut T} {A : SpinColors H}
    (h : C.Equivariant A) (hT : T.V 2 = ⊤) :
    Module.finrank ℂ (D.rotation.eigenspace 1) = (if NeutralLabel i j then 1 else 0) ∧
    ∀ a, Module.finrank ℂ (D.rotation.eigenspace (colorPhase a)) =
      if ChargedLabel i j then 1 else 0 := by
  have hp := C.projects D
  by_cases hn : NeutralLabel i j
  · have hc := (show ∀ i j, NeutralLabel i j → ¬ ChargedLabel i j by decide) i j hn
    have ht : D.rotation.eigenspace 1 = ⊤ := by
      apply top_unique
      intro x _
      rw [Module.End.mem_eigenspace_iff, h.neutral hT hn, LinearMap.id_apply, one_smul]
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [ht, finrank_top, (D.dimension hT hp).2]
      simp [d4Multiplicity, hn]
    · have hz : D.rotation.eigenspace (colorPhase a) = ⊥ := by
        apply bot_unique
        intro x hx
        rw [Module.End.mem_eigenspace_iff, h.neutral hT hn, LinearMap.id_apply] at hx
        by_contra hne
        apply colorPhase_ne_one a
        exact smul_left_injective ℂ (show x ≠ 0 from hne) (hx.symm.trans (one_smul ℂ x).symm)
      rw [hz, finrank_bot, ite_eq_right hc]
  by_cases hc : ChargedLabel i j
  · rw [no_fixed_charged hT hp hc, finrank_bot, ite_eq_right hn, ite_eq_left hc]
    exact ⟨rfl, fun a ↦ (D.charge_line hT hp hc a).2⟩
  have hz (μ : ℂ) : D.rotation.eigenspace μ = ⊥ := by
    apply bot_unique
    rw [← D.span_zero hn hc, D.spans hT hp]
    exact le_top
  rw [hz 1, finrank_bot, ite_eq_right hn, ite_eq_right hc]
  exact ⟨rfl, fun a ↦ by rw [hz (colorPhase a), finrank_bot]⟩

end PairDictionary

/-- Rotation fixes all eight neutral primary lines. The two remaining color
characters each occur twice, once on each charged diagonal. -/
theorem color_spectrum {O : Orbit} {P : Fin 6 → Fin 6 → Type*}
    [∀ i j, NormedAddCommGroup (P i j)] [∀ i j, InnerProductSpace ℂ (P i j)]
    (hT : T.V 2 = ⊤) (A : SpinColors H) (D : ∀ i j, PairDictionary O i j (P i j))
    (C : ∀ i j, (D i j).Cut T) (he : ∀ i j, (C i j).Equivariant A) :
    (∀ i j, NeutralLabel i j → (D i j).rotation = LinearMap.id) ∧
    (∑ i, ∑ j, Module.finrank ℂ ((D i j).rotation.eigenspace 1)) = 8 ∧
    ∀ a, (∑ i, ∑ j, Module.finrank ℂ ((D i j).rotation.eigenspace (colorPhase a))) = 2 := by
  refine ⟨fun i j ↦ (he i j).neutral hT, ?_, fun a ↦ ?_⟩
  · simp_rw [fun i j ↦ ((he i j).dimensions hT).1]
    decide
  · simp_rw [fun i j ↦ ((he i j).dimensions hT).2 a]
    decide

end StatMech.ThreeState.Generation
