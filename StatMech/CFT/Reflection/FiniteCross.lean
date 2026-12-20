module

public import StatMech.Analysis.CrossRatioBound
public import StatMech.CFT.Reflection.Words
public import StatMech.Potts.CircuitRatio
public import StatMech.Potts.ExteriorTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The charged cross comparison before taking either limit

The outer word is reflected on the lattice. The test for a trapped component
uses only the inner word. Its one-arm factor must work for both outer words.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

variable {k R : ℕ}

/-- Edge sets for the two restrictions and the vertex sets for the inner test and target. -/
structure Cuts (M : SpinMesh) where
  inside : Finset M.E
  outside : Finset M.E
  boundary : Set M.V
  box : Set M.V

abbrev chargeEvent (k R : ℕ) (X Y : UpperWord) :=
  (normalized k R).balanced (signs X Y) (squarePoint k ∘ latticeSites k X Y)

namespace Cuts

variable (D : Cuts (normalized k R))

/-- Test only the components of the inner restriction which miss the boundary. -/
def test (Y : UpperWord) :=
  (normalized k R).net.interiorNeutral
    ((normalized k R).site ∘ squarePoint k ∘ cell k ∘ Y.x) (clock ∘ Y.s) D.inside D.boundary

/-- The sign flips with reflection. The connecting path uses all the open edges. -/
def target (X : UpperWord) :=
  (normalized k R).net.hitsExteriorTarget D.outside
    ((normalized k R).site ∘ squarePoint k ∘ mirror ∘ cell k ∘ X.x)
    (fun i ↦ clock (!(X.s i))) (∑ i, clock (!(X.s i))) D.box

/-- Two circuit comparisons and a target-independent one-arm approximation.
The comparisons concern ordinary probabilities with no spin normalization. -/
structure Witness (X Y : UpperWord) (p δ : ℝ) : Prop where
  inner : ∃ I : Finset (normalized k R).E → Prop, Monotone I ∧
    1 - δ ≤ (normalized k R).event 0 I ∧
    ∀ A, D.test Y A ∧ D.target X A → I A → chargeEvent k R X Y A
  outer : ∃ O : Finset (normalized k R).E → Prop, Monotone O ∧
    1 - δ ≤ (normalized k R).event 0 O ∧
    ∀ A, chargeEvent k R X Y A → O A → D.test Y A ∧ D.target X A
  nonneg : 0 ≤ p
  lower : (1 - δ) * p * (normalized k R).event 0 (D.target X) ≤
    (normalized k R).event 0 (fun A ↦ D.test Y A ∧ D.target X A)
  upper : (normalized k R).event 0 (fun A ↦ D.test Y A ∧ D.target X A) ≤
    (1 + δ) * p * (normalized k R).event 0 (D.target X)

theorem circuit_ratio {X Y : UpperWord} {p δ : ℝ} (h : D.Witness X Y p δ) :
    (normalized k R).CircuitRatio (chargeEvent k R X Y) (D.test Y) (D.target X) p δ :=
  ⟨(normalized k R).net.interiorNeutral_mono _ _ _ _,
    (normalized k R).net.hitsExteriorTarget_mono _ _ _ _ _,
    h.inner, h.outer, h.nonneg, h.lower, h.upper⟩

end Cuts

private theorem box_entry (k R : ℕ) (X Y : UpperWord) :
    (boxGram k R X Y).re = (unitScale k ^ X.n * unitScale k ^ Y.n) *
      (normalized k R).event 0 (chargeEvent k R X Y) := by
  rw [boxGram, SpinMesh.moment_eq, Complex.ofReal_re, ← pow_add]
  simp only [chargeEvent, SpinMesh.event, pow_zero, one_mul]
  rfl

/-- The same cuts work for the four entries. Each inner word keeps the same
one-arm factor when changing the exterior target. -/
def BoxCross (k R : ℕ) (X Y U V : UpperWord) (δ : ℝ) : Prop :=
  ∃ (D : Cuts (normalized k R)) (p q : ℝ),
    D.Witness X Y p δ ∧ D.Witness X V q δ ∧ D.Witness U Y p δ ∧ D.Witness U V q δ

theorem BoxCross.bound {X Y U V : UpperWord} {δ : ℝ}
    (h : BoxCross k R X Y U V δ) (hd : 0 ≤ δ) (hs : δ ≤ 1/8) :
    (boxGram k R X Y).re * (boxGram k R U V).re ≤
      (1 + 64 * δ) * ((boxGram k R X V).re * (boxGram k R U Y).re) := by
  obtain ⟨D, p, q, h₁, h₂, h₃, h₄⟩ := h
  have entry {A B : UpperWord} {z : ℝ} (w : D.Witness A B z δ) :
      RelativeEntry δ ((normalized k R).event 0 (chargeEvent k R A B))
        ((normalized k R).event 0 (D.target A) * z) := by
    rw [mul_comm _ z]
    exact (D.circuit_ratio w).bounds ((normalized k R).net.neutral_mono _ _) hd (by linarith)
  have he := relative_cross hd hs
    ((normalized k R).event_nonneg 0 _) ((normalized k R).event_nonneg 0 _)
    ((normalized k R).event_nonneg 0 _) ((normalized k R).event_nonneg 0 _)
    (entry h₁) (entry h₂) (entry h₃) (entry h₄)
  have hp := pow_nonneg (unitScale_pos k).le (X.n + Y.n + U.n + V.n)
  simp only [pow_add] at hp
  rw [box_entry, box_entry, box_entry, box_entry]
  convert mul_le_mul_of_nonneg_left he hp using 1 <;> ring

end StatMech.ThreeState.OS
