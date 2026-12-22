module

public import OAI.Probability.CriticalZ3.Conditioning

/-!
# Closing a random set of fresh bits

An event `A` and a finite set `F` of bits are determined by the bits in `J`, and on `A` the set `F`
avoids `J`. Then `A` and the closing of all bits in `F` have joint probability at most `P(A)` times
the largest possible product of closing probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical
open OAI OAI.InfiniteConditioning
open OAI.ProductCylinder (law DeterminedBy extend)
namespace StatMech.SiteBond

variable {E : Type} [Countable E]

theorem closed_probability_le (p : E → Set.Icc (0 : ℝ) 1) (J : Finset E) {A : Set (E → Bool)}
    (hA : DeterminedBy (F := Prop) J fun ω ↦ ω ∈ A) {F : (E → Bool) → Finset E}
    (hF : DeterminedBy J F) (hJ : ∀ ω ∈ A, Disjoint J (F ω)) {δ : ℝ}
    (hδ : ∀ ω ∈ A, ∏ e ∈ F ω, (1 - (p e : ℝ)) ≤ δ) :
    (law p).real (A ∩ {ω | ∀ e ∈ F ω, ω e = false}) ≤ (law p).real A * δ := by
  let S : (J → Bool) → Set (E → Bool) := fun a ↦
    if extend J a ∈ A then allValue (F (extend J a)) false else ∅
  let T : (J → Bool) → Set (E → Bool) := fun a ↦ if extend J a ∈ A then Set.univ else ∅
  have hS (a) : MeasurableSet (S a) := by
    dsimp only [S]; split_ifs
    · exact measurableSet_allValue _ _
    · exact MeasurableSet.empty
  have hT (a) : MeasurableSet (T a) := by
    dsimp only [T]; split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have hA' (ω : E → Bool) : ω ∈ A ↔ extend J (J.restrict ω) ∈ A :=
    iff_of_eq (ProductCylinder.determinedBy_eq_extend hA ω)
  have hF' (ω : E → Bool) : F ω = F (extend J (J.restrict ω)) :=
    ProductCylinder.determinedBy_eq_extend hF ω
  have h1 : A ∩ {ω | ∀ e ∈ F ω, ω e = false} = {ω | ω ∈ S (J.restrict ω)} := by
    ext ω
    by_cases h : ω ∈ A
    · simp only [Set.mem_inter_iff, h, true_and, Set.mem_ofPred_eq, S, (hA' ω).mp h, ite_true,
        allValue, ← hF' ω]
    · have h' : extend J (J.restrict ω) ∉ A := fun hh ↦ h ((hA' ω).mpr hh)
      simp [S, h, h']
  have h2 : A = {ω | ω ∈ T (J.restrict ω)} := by
    ext ω
    by_cases h : ω ∈ A
    · simp [T, h, (hA' ω).mp h]
    · have h' : extend J (J.restrict ω) ∉ A := fun hh ↦ h ((hA' ω).mpr hh)
      simp [T, h, h']
  have h3 : (law p).real A = ∑ a, (law p).real (pattern J (extend J a)) *
      (law (fixedParameter p J (extend J a))).real (T a) := by
    rw [← measure_select p J T hT, ← h2]
  rw [h1, measure_select p J S hS, h3, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  by_cases ha : extend J a ∈ A
  · simp only [S, T, ha, ite_true, probReal_univ, one_mul]
    rw [fixed_determined_probability p J _ (hJ _ ha) _ _ (allValue_determined _ _),
      allValue_probability]
    simpa [bitProbability] using hδ _ ha
  · simp [S, T, ha]

omit [Countable E] in
/-- Two events determined by disjoint finite sets of bits. -/
theorem inter_probability (p : E → Set.Icc (0 : ℝ) 1) {J J' : Finset E} (h : Disjoint J J')
    {A A' : Set (E → Bool)} (hA : DeterminedBy (F := Prop) J fun ω ↦ ω ∈ A)
    (hA' : DeterminedBy (F := Prop) J' fun ω ↦ ω ∈ A') :
    (law p).real (A ∩ A') = (law p).real A * (law p).real A' := by
  have := (indepSet_determined p J J' h A A' hA hA').measure_inter_eq_mul
  rw [Measure.real_def, this, ENNReal.toReal_mul]
  rfl

end StatMech.SiteBond
