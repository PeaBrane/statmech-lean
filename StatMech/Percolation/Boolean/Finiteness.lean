module

public import StatMech.Percolation.Boolean.Mesh
public import StatMech.Percolation.Boolean.Poisson

/-! A finite void functional gives a finite cloud almost surely. Count the occupied cells
of finer and finer partitions, with Fatou's lemma in place of a point-process construction. -/
@[expose] public section
noncomputable section
open Classical MeasureTheory Filter
open scoped ENNReal
namespace StatMech.Boolean

variable {X Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem hit_measure_le (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X)
    [IsFiniteMeasure ν] (η : Ω → Set X) (B : Set X)
    (hm : MeasurableSet {ω | Disjoint (η ω) B})
    (hv : μ.real {ω | Disjoint (η ω) B} = Real.exp (-ν.real B)) :
    μ {ω | Disjoint (η ω) B}ᶜ ≤ ν B := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real {ω | Disjoint (η ω) B}ᶜ ≤ ν.real B
  rw [probReal_compl_eq_one_sub hm, hv]
  linarith [Real.add_one_le_exp (-ν.real B)]

/-- The expectation of the number of occupied cells is bounded by the total intensity. -/
theorem lintegral_image_encard_le (μ : Measure Ω) (ν : Measure X)
    (η : Ω → Set X) (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (hh : ∀ B : Set X, MeasurableSet B → μ {ω | Disjoint (η ω) B}ᶜ ≤ ν B)
    {V : Type*} [Fintype V] (q : X → V) (hq : ∀ v, MeasurableSet (q ⁻¹' {v})) :
    Measurable (fun ω => ((q '' η ω).encard : ℝ≥0∞)) ∧
      (∫⁻ ω, ((q '' η ω).encard : ℝ≥0∞) ∂μ) ≤ ν Set.univ := by
  let E (v : V) := {ω | Disjoint (η ω) (q ⁻¹' {v})}ᶜ
  have hE (v) : MeasurableSet (E v) := (hm _ (hq v)).compl
  have h : (fun ω => ((q '' η ω).encard : ℝ≥0∞)) =
      fun ω => ∑ v, (E v).indicator (1 : Ω → ℝ≥0∞) ω := by
    funext ω
    simp only [Set.indicator_apply, Pi.one_apply, E, Set.mem_compl_iff, Set.mem_ofPred_eq,
      ← Set.disjoint_image_left, Set.disjoint_singleton_right, not_not, Finset.sum_boole]
    have eq : q '' η ω = ↑(Finset.univ.filter fun v => v ∈ q '' η ω) := by ext; simp
    nth_rw 1 [eq]
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  rw [h]
  have hI (v) (_ : v ∈ Finset.univ) : Measurable ((E v).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator (hE v)
  refine ⟨Finset.univ.measurable_fun_sum hI, ?_⟩
  rw [lintegral_finsetSum _ hI]
  calc
    _ ≤ ∑ v, ν (q ⁻¹' {v}) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [lintegral_indicator_one (hE v)]
      exact hh _ (hq v)
    _ ≤ ν Set.univ := by
      rw [← measure_biUnion_finset (Set.pairwiseDisjoint_fiber q (Finset.univ : Finset V))
          (fun v _ => hq v)]
      exact measure_mono (Set.subset_univ _)

omit [MeasurableSpace X] in
theorem liminf_image_encard [MetricSpace X] {V : ℕ → Type*} (q : ∀ n, X → V n)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y, q n x = q n y → dist x y < ε)
    (S : Set X) :
    liminf (fun n => ((q n '' S).encard : ℝ≥0∞)) atTop = S.encard := by
  have h (s : Finset X) (hs : (s : Set X) ⊆ S) :
      (s.card : ℝ≥0∞) ≤ liminf (fun n => ((q n '' S).encard : ℝ≥0∞)) atTop := by
    have ev : ∀ᶠ n in atTop, Set.InjOn (q n) (s : Set X) := by
      have e : ∀ᶠ n in atTop, ∀ x ∈ s, ∀ y ∈ s, q n x = q n y → x = y := by
        refine s.eventually_all.mpr fun x _ => s.eventually_all.mpr fun y _ => ?_
        by_cases hxy : x = y
        · exact Eventually.of_forall fun _ _ => hxy
        filter_upwards [hmesh _ (dist_pos.mpr hxy)] with n hn
        exact fun he => (lt_irrefl _ (hn x y he)).elim
      exact e.mono fun _ hn _ hx _ hy => hn _ hx _ hy
    refine le_liminf_of_le (h := ?_)
    filter_upwards [ev] with n hn
    have sub : (↑(s.image (q n)) : Set (V n)) ⊆ q n '' S := by
      rw [Finset.coe_image]
      exact Set.image_mono hs
    have h' := ENat.toENNReal_le.mpr (Set.encard_mono sub)
    rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hn, ENat.toENNReal_coe] at h'
  refine le_antisymm (liminf_le_of_frequently_le (Eventually.frequently ?_)) ?_
  · exact Eventually.of_forall fun n => ENat.toENNReal_le.mpr (Set.encard_image_le _ _)
  · rcases S.finite_or_infinite with hS | hS
    · rw [hS.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      exact h _ (by simp)
    · by_contra! hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hlt)
      obtain ⟨s, hs, rfl⟩ := hS.exists_subset_card_eq n
      exact hn.not_ge (h s hs)

variable [MetricSpace X] [BorelSpace X]

/-- The expected number of distinct points is at most the total intensity. This also
applies to clouds satisfying just the first moment upper bound on hitting probabilities. -/
theorem lintegral_encard_le (hX : TotallyBounded (Set.univ : Set X))
    (μ : Measure Ω) (ν : Measure X) (η : Ω → Set X)
    (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (hh : ∀ B : Set X, MeasurableSet B → μ {ω | Disjoint (η ω) B}ᶜ ≤ ν B) :
    Measurable (fun ω => ((η ω).encard : ℝ≥0∞)) ∧
      (∫⁻ ω, ((η ω).encard : ℝ≥0∞) ∂μ) ≤ ν Set.univ := by
  obtain ⟨V, q, hV, hq, _, _, hmesh⟩ := exists_mesh hX Set.finite_empty MeasurableSet.empty
  let inst (n : ℕ) : Fintype (V n) := Fintype.ofFinite _
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => (q n '' η ω).encard
  have hf (n) : Measurable (f n) ∧ (∫⁻ ω, f n ω ∂μ) ≤ ν Set.univ :=
    lintegral_image_encard_le μ ν η hm hh (q n) (hq n)
  have heq : (fun ω => ((η ω).encard : ℝ≥0∞)) =
      fun ω => liminf (fun n => f n ω) atTop :=
    funext fun ω => (liminf_image_encard q hmesh (η ω)).symm
  rw [heq]
  have hmeas (n) := (hf n).1
  refine ⟨Measurable.liminf hmeas, (lintegral_liminf_le hmeas).trans ?_⟩
  exact liminf_le_of_frequently_le (Eventually.of_forall fun n => (hf n).2).frequently

/-- No local finiteness hypothesis on the random set is needed in a totally bounded window. -/
theorem ae_finite_of_void (hX : TotallyBounded (Set.univ : Set X))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Ω → Set X) (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (hv : ∀ B : Set X, MeasurableSet B →
      μ.real {ω | Disjoint (η ω) B} = Real.exp (-ν.real B)) :
    ∀ᵐ ω ∂μ, (η ω).Finite := by
  obtain ⟨h, h'⟩ := lintegral_encard_le hX μ ν η hm fun B hB =>
    hit_measure_le μ ν η B (hm B hB) (hv B hB)
  filter_upwards [ae_lt_top h (ne_top_of_le_ne_top (measure_ne_top _ _) h')] with ω hω
  apply Set.encard_ne_top_iff.mp
  intro heq
  rw [heq, ENat.toENNReal_top] at hω
  exact lt_irrefl _ hω

end StatMech.Boolean
