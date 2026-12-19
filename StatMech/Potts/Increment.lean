module

public import StatMech.Potts.NeutralPair
import Mathlib.Data.Finset.Max

/-!
# First witnesses and the neutral-pair covariance

The inside tests grow with the radius. The exterior tests grow as the radius decreases.
The resulting increments need not be increasing events in the bond configuration.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SpinMesh

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A partition of an event, allowing empty pieces. -/
structure Increments (M : SpinMesh) (P : Finset M.E → Prop) where
  event : ι → Finset M.E → Prop
  cover : ∀ A, P A ↔ ∃ i, event i A
  unique : ∀ {A i j}, event i A → event j A → i = j

namespace Increments

variable {M : SpinMesh} {P Q : Finset M.E → Prop}

/-- First successful test when the largest radius gives the unrestricted event. -/
def inside [LinearOrder ι] [OrderTop ι] (T : ι → Finset M.E → Prop)
    (h : Monotone T) (ht : T ⊤ = P) : M.Increments (ι := ι) P where
  event i A := T i A ∧ ∀ j, T j A → i ≤ j
  cover A := by
    rw [← ht]
    constructor
    · intro ha
      let S := univ.filter fun i ↦ T i A
      have hs : S.Nonempty := ⟨⊤, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
      obtain ⟨i, hi, hm⟩ := S.exists_min_image id hs
      exact ⟨i, (mem_filter.mp hi).2, fun j hj ↦ hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
    rintro ⟨i, hi, _⟩
    exact h (le_top : i ≤ ⊤) A hi
  unique hi hj := le_antisymm (hi.2 _ hj.1) (hj.2 _ hi.1)

/-- The first exterior witness is found by scanning the same radii in reverse. -/
def outside [LinearOrder ι] [OrderBot ι] (T : ι → Finset M.E → Prop)
    (h : Antitone T) (ht : T ⊥ = P) : M.Increments (ι := ι) P :=
  inside (ι := ιᵒᵈ) T (fun _ _ hij ↦ h hij) ht

theorem outside_iff [LinearOrder ι] [OrderBot ι] (T : ι → Finset M.E → Prop)
    (h : Antitone T) (ht : T ⊥ = P) (i : ι) (A : Finset M.E) :
    (outside T h ht).event i A ↔ T i A ∧ ∀ j, T j A → j ≤ i := Iff.rfl

variable (a : M.Increments (ι := ι) P) (b : M.Increments (ι := κ) Q)

def inter : M.Increments (ι := ι × κ) (fun A ↦ P A ∧ Q A) where
  event ij A := a.event ij.1 A ∧ b.event ij.2 A
  cover A := by
    rw [a.cover, b.cover]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨(i, j), hi, hj⟩,
      fun ⟨ij, hi, hj⟩ ↦ ⟨⟨ij.1, hi⟩, ⟨ij.2, hj⟩⟩⟩
  unique h h' := Prod.ext (a.unique h.1 h'.1) (b.unique h.2 h'.2)

theorem indicator (A : Finset M.E) :
    (if P A then (1 : ℝ) else 0) = ∑ i, if a.event i A then 1 else 0 := by
  by_cases hp : P A
  · obtain ⟨i, hi⟩ := (a.cover A).mp hp
    rw [sum_eq_single i, ite_eq_left hi, ite_eq_left hp]
    · exact fun j _ hj ↦ ite_eq_right (fun he ↦ hj (a.unique he hi))
    simp
  have hn (i) : ¬a.event i A := fun hi ↦ hp ((a.cover A).mpr ⟨i, hi⟩)
  simp [hp, hn]

theorem event_sum (n : ℕ) : M.event n P = ∑ i, M.event n (a.event i) := by
  simp only [SpinMesh.event, Weight.expect, smul_eq_mul, a.indicator, mul_sum]
  rw [sum_comm]

end Increments

/-- Both terms in the covariance split over the two partitions, even when the
individual increments have covariances of different signs. -/
theorem covariance_increments (M : SpinMesh) {P Q : Finset M.E → Prop}
    (a : M.Increments (ι := ι) P) (b : M.Increments (ι := κ) Q) :
    M.covariance P Q = ∑ i, ∑ j, M.covariance (a.event i) (b.event j) := by
  unfold covariance
  rw [(a.inter b).event_sum, Fintype.sum_prod_type, a.event_sum, b.event_sum, sum_mul]
  simp only [Increments.inter, mul_sum, sum_sub_distrib]

end StatMech.ThreeState.SpinMesh
