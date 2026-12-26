module

public import StatMech.FK.Tiles.Screening
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Screening on a single fiber

Fix the retained bonds P and apply four functions to the remaining bonds.
The intersection can be reunited with P without changing the key, while the
union already belongs to the opposite corner.
-/

@[expose] public section
noncomputable section
open Finset
open scoped FinsetFamily
namespace StatMech.Tiles.Occupation

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The screened mass at the fully open corner, restricted to a fixed key,
obeys the reverse minor bound with the same key in the inner-open corner. -/
theorem screen_fiber {w : Finset E → ℝ} {I O : Finset E} {key : Finset E → Finset E}
    {good : Finset E → Prop} [DecidablePred good] (pos : ∀ A, 0 < w A)
    (lat : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B)) (sp : Split w I O key good)
    (P : Finset E) :
    (∑ A ∈ ((cell I O univ univ).filter good).filter (fun A ↦ key A = P), w A) *
        table w I O ∅ ∅ ≤
      (∑ A ∈ (cell I O univ ∅).filter (fun A ↦ key A = P), w A) * table w I O ∅ univ := by
  let S := ((cell I O univ univ).filter good).filter (fun A ↦ key A = P)
  let T := S.image (· \ P)
  let D := cell I O ∅ ∅
  let u := fun X ↦ w P / w ∅ * w X
  have hc := (div_pos (pos P) (pos ∅)).le
  have hw : 0 ≤ w := fun A ↦ (pos A).le
  have hu : 0 ≤ u := fun X ↦ mul_nonneg hc (hw X)
  have holley (X B : Finset E) : u X * w B ≤ u (X ∩ B) * w (X ∪ B) := by
    simpa only [u, mul_assoc] using mul_le_mul_of_nonneg_left (lat X B) hc
  have facts (A) (hA : A ∈ S) : P ⊆ A ∧ I ⊆ P ∧ O ⊆ A \ P ∧ Disjoint P O ∧
      ∀ X ⊆ A \ P, u X = w (P ∪ X) ∧ key (P ∪ X) = P := by
    obtain ⟨hag, hp⟩ := mem_filter.mp hA
    obtain ⟨ha, hg⟩ := mem_filter.mp hag
    have ho : O ⊆ A := inter_eq_right.mp ((mem_filter.mp ha).2.2.trans (univ_inter O))
    have hd := sp.outer A ha hg
    dsimp only [u]
    rw [← hp]
    refine ⟨sp.sub A ha hg, sp.inner A ha hg, ?_, hd, ?_⟩
    · exact fun _ he ↦ mem_sdiff.mpr ⟨ho he, disjoint_right.mp hd he⟩
    intro X hx
    refine ⟨?_, sp.stable A ha hg X hx⟩
    rw [div_mul_eq_mul_div, div_eq_iff (pos ∅).ne']
    exact (sp.factor A ha hg X hx).symm
  have strip : (∑ A ∈ S, w A) = ∑ X ∈ T, u X := by
    have inj : Set.InjOn (· \ P) ↑S :=
      (superset_injOn_sdiff P).mono fun A hA ↦ (facts A hA).1
    unfold T
    rw [sum_image inj]
    refine sum_congr rfl fun A hA ↦ ?_
    obtain ⟨hsub, _, _, _, hf⟩ := facts A hA
    rw [(hf _ subset_rfl).1, union_sdiff_of_subset hsub]
  have meet (Y) (hY : Y ∈ T ⊼ D) : Disjoint P Y ∧ u Y = w (P ∪ Y) ∧
      P ∪ Y ∈ (cell I O univ ∅).filter (fun A ↦ key A = P) := by
    obtain ⟨X, hX, B, hB, rfl⟩ := mem_infs.mp hY
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨_, hi, _, ho, hf⟩ := facts A hA
    have hb : Disjoint B O :=
      disjoint_iff_inter_eq_empty.mpr ((mem_filter.mp hB).2.2.trans (empty_inter O))
    obtain ⟨he, hk⟩ := hf ((A \ P) ∩ B) inter_subset_left
    refine ⟨disjoint_of_subset_right inter_subset_left disjoint_sdiff, he,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hk⟩⟩
    · exact (inter_eq_right.mpr (subset_trans hi subset_union_left)).trans (univ_inter I).symm
    · rw [empty_inter]
      exact disjoint_iff_inter_eq_empty.mp
        (disjoint_union_left.mpr ⟨ho, disjoint_of_subset_left inter_subset_right hb⟩)
  have join : T ⊻ D ⊆ cell I O ∅ univ := by
    intro Z hZ
    obtain ⟨X, hX, B, hB, rfl⟩ := mem_sups.mp hZ
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨_, hi, ho, _⟩ := facts A hA
    have hb : Disjoint B I :=
      disjoint_iff_inter_eq_empty.mpr ((mem_filter.mp hB).2.1.trans (empty_inter I))
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [empty_inter]
      exact disjoint_iff_inter_eq_empty.mp
        (disjoint_union_left.mpr ⟨disjoint_of_subset_right hi sdiff_disjoint, hb⟩)
    · exact (inter_eq_right.mpr (subset_trans ho subset_union_left)).trans (univ_inter O).symm
  rw [strip]
  refine (Finset.four_functions_theorem univ hu hw hu hw (fun X _ B _ ↦ holley X B)
    (𝒜 := T) (ℬ := D) (fun X _ ↦ mem_powerset.mpr (subset_univ X))
    (fun B _ ↦ mem_powerset.mpr (subset_univ B))).trans ?_
  refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg join fun A _ _ ↦ hw A)
    (sum_nonneg fun A _ ↦ hw A) (sum_nonneg fun A _ ↦ hw A)
  refine sum_le_sum_of_injOn (P ∪ ·) ?_ ?_ (fun Y hY ↦ (meet Y hY).2.1.le) (fun A _ _ ↦ hw A)
  · intro Y hY Z hZ h
    simpa only [union_sdiff_cancel_left (meet Y hY).1, union_sdiff_cancel_left (meet Z hZ).1]
      using congrArg (· \ P) h
  · intro A hA
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hA
    exact (meet Y hY).2.2

end StatMech.Tiles.Occupation
