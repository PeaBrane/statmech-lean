module

public import StatMech.FK.Tiles.ScreenBound
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# A finite cover by decreasing screening tests

Fixing two occupation traces preserves meets and joins. The four functions theorem
therefore gives positive association inside the cell, even for overlapping tests.
We work with masses throughout so a cell of mass zero needs no conditional law.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.Occupation

variable {E : Type} [Fintype E] [DecidableEq E] {w : Finset E → ℝ}
  {I O : Finset E} {P Q good : Finset E → Prop} {C D : ℝ}

/-- Two decreasing events are positively associated after fixing both traces. -/
theorem cell_fkg (hw : ∀ A, 0 ≤ w A)
    (lat : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B))
    (hp : Antitone P) (hq : Antitone Q) (I O a b : Finset E) :
    (∑ A ∈ (cell I O a b).filter P, w A) * (∑ A ∈ (cell I O a b).filter Q, w A) ≤
      (∑ A ∈ (cell I O a b).filter (fun A ↦ P A ∧ Q A), w A) * table w I O a b := by
  refine (four_functions_theorem w w w w hw hw hw hw lat _ _).trans ?_
  refine mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ ↦ hw A)
    (sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ ↦ hw A)
    (sum_nonneg fun A _ ↦ hw A) (sum_nonneg fun A _ ↦ hw A)
  · intro S hS
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_infs.mp hS
    obtain ⟨ha, hP⟩ := mem_filter.mp hA
    obtain ⟨hb, hQ⟩ := mem_filter.mp hB
    obtain ⟨hai, hao⟩ := (mem_filter.mp ha).2
    obtain ⟨hbi, hbo⟩ := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
      hp inter_subset_left hP, hq inter_subset_right hQ⟩
    · rw [inter_inter_distrib_right, hai, hbi, inter_self]
    · rw [inter_inter_distrib_right, hao, hbo, inter_self]
  · intro S hS
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_sups.mp hS
    obtain ⟨hai, hao⟩ := (mem_filter.mp (mem_filter.mp hA).1).2
    obtain ⟨hbi, hbo⟩ := (mem_filter.mp (mem_filter.mp hB).1).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [union_inter_distrib_right, hai, hbi, union_self]
    · rw [union_inter_distrib_right, hao, hbo, union_self]

/-- Intersecting two decreasing screening tests multiplies their cost bounds. -/
theorem ScreenBound.inter (hP : ScreenBound w I O P C) (hQ : ScreenBound w I O Q D)
    (hw : ∀ A, 0 ≤ w A) (lat : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B))
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hp : Antitone P) (hq : Antitone Q) :
    ScreenBound w I O (fun A ↦ P A ∧ Q A) (C * D) := by
  unfold ScreenBound at *
  have hcd := mul_nonneg hc hd
  by_cases ht : 0 < table w I O univ univ
  · apply le_of_mul_le_mul_right _ ht
    refine (mul_le_mul hP hQ ht.le (ht.le.trans hP)).trans ?_
    rw [mul_mul_mul_comm, mul_assoc (C * D),
      filter_congr_decidable _ (fun A ↦ P A ∧ Q A) (fun _ ↦ Classical.propDecidable _)]
    exact mul_le_mul_of_nonneg_left (cell_fkg hw lat hp hq I O univ univ) hcd
  exact (le_of_not_gt ht).trans (mul_nonneg hcd (sum_nonneg fun A _ ↦ hw A))

/-- Enlarge the good event on the prescribed cell and allow a larger cost. -/
theorem ScreenBound.mono (hP : ScreenBound w I O P C) (hw : ∀ A, 0 ≤ w A)
    (hd : 0 ≤ D) (hcd : C ≤ D) (h : ∀ A ∈ cell I O univ univ, P A → good A) :
    ScreenBound w I O good D := by
  unfold ScreenBound at hP ⊢
  refine hP.trans (mul_le_mul hcd (sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ ↦ hw A)
    (sum_nonneg fun A _ ↦ hw A) hd)
  intro A hA
  obtain ⟨ha, he⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨ha, h A ha he⟩

variable {ι : Type*} {k : ℕ}

/-- If passing at most `k` decreasing tests suffices for screening, and each test
has conditional probability at least `1 / C`, the total cost is at most `C ^ k`. -/
theorem ScreenBound.of_cover (hw : ∀ A, 0 ≤ w A)
    (lat : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B))
    (event : ι → Finset E → Prop) (s : Finset ι) (hc : 1 ≤ C) (hk : s.card ≤ k)
    (hdec : ∀ i ∈ s, Antitone (event i)) (hmass : ∀ i ∈ s, ScreenBound w I O (event i) C)
    (hgood : ∀ A ∈ cell I O univ univ, (∀ i ∈ s, event i A) → good A) :
    ScreenBound w I O good (C ^ k) := by
  have hc₀ := zero_le_one.trans hc
  have hall : ScreenBound w I O (fun A ↦ ∀ i ∈ s, event i A) (C ^ s.card) := by
    clear hk hgood
    induction s using Finset.induction_on with
    | empty => simp [ScreenBound, table, cell]
    | insert i s hi ih =>
      have hd (j) (hj : j ∈ s) := hdec j (mem_insert_of_mem hj)
      have ht := ih hd fun j hj ↦ hmass j (mem_insert_of_mem hj)
      have ha : Antitone (fun A ↦ ∀ j ∈ s, event j A) :=
        fun _ _ hAB h j hj ↦ hd j hj hAB (h j hj)
      have h := (hmass i (mem_insert_self ..)).inter ht hw lat hc₀ (pow_nonneg hc₀ _)
        (hdec i (mem_insert_self ..)) ha
      simpa only [forall_mem_insert, card_insert_of_notMem hi, pow_succ'] using h
  exact hall.mono hw (pow_nonneg hc₀ _) (pow_le_pow_right₀ hc hk) hgood

/-- The cover bound for FK measures with nonnegative activities and real `q ≥ 1`. -/
theorem ScreenBound.of_fk_cover {V : Type} [Fintype V] (G : Network V E) (v : E → ℝ) (q : ℝ)
    (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (event : ι → Finset E → Prop) (s : Finset ι)
    (hc : 1 ≤ C) (hk : s.card ≤ k) (hdec : ∀ i ∈ s, Antitone (event i))
    (hmass : ∀ i ∈ s, ScreenBound (G.fkMass v q) I O (event i) C)
    (hgood : ∀ A ∈ cell I O univ univ, (∀ i ∈ s, event i A) → good A) :
    ScreenBound (G.fkMass v q) I O good (C ^ k) :=
  ScreenBound.of_cover (G.fkMass_nonneg v hv (zero_le_one.trans hq)) (G.fkMass_fkg hv hq)
    event s hc hk hdec hmass hgood

end StatMech.Tiles.Occupation
