module

public import StatMech.CFT.Reflection.ChargeSplit
public import StatMech.Potts.InnerCircuit
public import StatMech.Potts.OuterCircuit

/-!
# Path conditions for the charged comparison

Charge balance on clusters follows from two purely geometric joining properties.
The remaining measure inputs are high-probability increasing events ensuring these
properties and a one-arm ratio for the prescribed inner and exterior tests.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.OS
open Classical SquareBox

variable {k R : ℕ}

/-- Conditions imposed on the two restrictions at a fixed mesh and volume.
The factor p is shared when the exterior word changes. -/
structure Cuts.Geometry (D : Cuts (normalized k R)) (X Y : UpperWord) (p δ : ℝ) : Prop where
  sites : ∀ i, innerMarks k R Y i ∈ D.box
  boundary : ∀ A i, (normalized k R).net.ExteriorEscape D.inside
      (outerMarks k R X) (innerMarks k R Y) A i →
    ∃ z ∈ D.boundary, (normalized k R).net.Linked (A ∩ D.inside) (innerMarks k R Y i) z
  inner : ∃ I : Finset (normalized k R).E → Prop, Monotone I ∧
    1 - δ ≤ (normalized k R).event 0 I ∧
    ∀ A, I A → ∀ i,
      (∃ z ∈ D.boundary, (normalized k R).net.Linked (A ∩ D.inside) (innerMarks k R Y i) z) →
      ∀ v ∈ (normalized k R).net.exteriorTarget D.outside (outerMarks k R X)
        (fun j ↦ clock (!(X.s j))) (∑ j, clock (!(X.s j))) A,
      (∃ u ∈ D.box, (normalized k R).net.Linked A u v) →
      (normalized k R).net.Linked A (innerMarks k R Y i) v
  outer : ∃ O : Finset (normalized k R).E → Prop, Monotone O ∧
    1 - δ ≤ (normalized k R).event 0 O ∧
    ∀ A, O A → (normalized k R).net.OuterCircuit D.outside
      (innerMarks k R Y) (outerMarks k R X) A
  nonneg : 0 ≤ p
  lower : (1 - δ) * p * (normalized k R).event 0 (D.target X) ≤
    (normalized k R).event 0 (fun A ↦ D.test Y A ∧ D.target X A)
  upper : (normalized k R).event 0 (fun A ↦ D.test Y A ∧ D.target X A) ≤
    (1 + δ) * p * (normalized k R).event 0 (D.target X)

theorem Cuts.Geometry.witness {D : Cuts (normalized k R)} {X Y : UpperWord} {p δ : ℝ}
    (h : D.Geometry X Y p δ) (a : Bool)
    (hx : (∑ i, clock (X.s i)) = clock a) (hy : (∑ i, clock (Y.s i)) = clock a) :
    D.Witness X Y p δ := by
  have ht : (∑ i, clock (!(X.s i))) = -clock a := by
    simp_rw [show ∀ b : Bool, clock (!b) = -clock b by intro b; cases b <;> decide]
    rw [Finset.sum_neg_distrib, hx]
  have hn : (∑ i, clock (!(X.s i))) ≠ 0 := by rw [ht]; cases a <;> decide
  obtain ⟨I, hI, hp, hi⟩ := h.inner
  obtain ⟨O, hO, hq, ho⟩ := h.outer
  refine ⟨⟨I, hI, hp, ?_⟩, ⟨O, hO, hq, ?_⟩, h.nonneg, h.lower, h.upper⟩
  · rintro A ⟨hX, hJ⟩ he
    apply (chargeEvent_iff k R X Y A).mpr
    exact (normalized k R).net.neutral_of_innerCircuit hX hJ (by rw [ht, neg_neg]; exact hy)
      (hi A he)
  · intro A hH he
    have hh := (chargeEvent_iff k R X Y A).mp hH
    exact ⟨(normalized k R).net.interiorNeutral_of_separation (h.boundary A)
      (fun c ↦ (add_comm _ _).trans (hh c)),
      (normalized k R).net.hitsExteriorTarget_of_outerCircuit h.sites rfl hn (ho A he) hh⟩

def BoxGeometry (k R : ℕ) (X Y U V : UpperWord) (δ : ℝ) : Prop :=
  ∃ (D : Cuts (normalized k R)) (p q : ℝ),
    D.Geometry X Y p δ ∧ D.Geometry X V q δ ∧ D.Geometry U Y p δ ∧ D.Geometry U V q δ

theorem BoxGeometry.toBoxCross {X Y U V : UpperWord} {δ : ℝ}
    (h : BoxGeometry k R X Y U V δ) (a : Bool)
    (hx : (∑ i, clock (X.s i)) = clock a) (hy : (∑ i, clock (Y.s i)) = clock a)
    (hu : (∑ i, clock (U.s i)) = clock a) (hv : (∑ i, clock (V.s i)) = clock a) :
    BoxCross k R X Y U V δ := by
  obtain ⟨D, p, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨D, p, q, h₁.witness a hx hy, h₂.witness a hx hv,
    h₃.witness a hu hy, h₄.witness a hu hv⟩

end StatMech.ThreeState.OS
