module

public import StatMech.Percolation.Boolean.Cells

/-! The Poisson Boolean failure comparison, §3. The void functional alone determines the
joint occupancy law of a finite measurable partition, even with deterministic sites added. -/
@[expose] public section
noncomputable section
open Classical MeasureTheory ProbabilityTheory OAI.HyperedgeComparison
namespace StatMech.Boolean

variable {V X Ω : Type*}

private def pattern (A B : Finset V) : Set (V → Bool) :=
  {f | (∀ i ∈ A, f i = false) ∧ (∀ i ∈ B, f i = true)}

/-- All finite avoidance probabilities determine the law of a finite family of bits.
Replace each prescribed one by an unconstrained bit minus a prescribed zero. -/
theorem eq_of_all_false [Fintype V] {P Q : Measure (V → Bool)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ A : Finset V, P.real {f | ∀ i ∈ A, f i = false} =
      Q.real {f | ∀ i ∈ A, f i = false}) : P = Q := by
  have aux (B A : Finset V) : P.real (pattern A B) = Q.real (pattern A B) := by
    induction B using Finset.induction_on generalizing A with
    | empty => simpa [pattern] using h A
    | @insert i B _ ih =>
      have eq : pattern A (insert i B) = pattern A B \ pattern (insert i A) B := by
        ext f
        simp [pattern]
        grind
      have sub : pattern (insert i A) B ⊆ pattern A B :=
        fun _ hf => ⟨fun j hj => hf.1 j (Finset.mem_insert_of_mem hj), hf.2⟩
      have mes : MeasurableSet (pattern (insert i A) B) :=
        (Set.to_countable _).measurableSet
      rw [eq, measureReal_sdiff sub mes, measureReal_sdiff sub mes, ih, ih]
  apply Measure.ext_of_measureReal_singleton
  intro f
  let A := Finset.univ.filter (fun i => f i = false)
  let B := Finset.univ.filter (fun i => f i = true)
  have heq : ({f} : Set (V → Bool)) = pattern A B := by
    ext g
    simp only [Set.mem_singleton_iff, pattern, Set.mem_ofPred_eq, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨fun _ hi => hi, fun _ hi => hi⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      cases e : f i with
      | false => exact h₀ i e
      | true => exact h₁ i e
  rw [heq, aux]

theorem law_all_false [Fintype V] (p : V → Set.Icc (0 : ℝ) 1) (A : Finset V) :
    (law p).real {f | ∀ i ∈ A, f i = false} = ∏ i ∈ A, (1 - (p i : ℝ)) := by
  change (law p).real ((A : Set V).pi (fun _ => {false})) = _
  rw [measureReal_def, law, Measure.pi_pi_finset, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact bernoulliMeasure_real_apply_of_notMem_of_mem (p i)
    (measurableSet_singleton false) (by simp) rfl

variable [MeasurableSpace Ω] [MeasurableSpace X]

/-- An occupied deterministic cell has probability one. For other cells this is the
complement of the probability of zero Poisson points. -/
def cellProb (ν : Measure X) (F : Set X) (q : X → V) (v : V) : Set.Icc (0 : ℝ) 1 :=
  if v ∈ q '' F then ⟨1, zero_le_one, le_rfl⟩
  else ⟨1 - Real.exp (-ν.real (q ⁻¹' {v})),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)),
    sub_le_self _ (Real.exp_pos _).le⟩

theorem measurable_occupied (η : Ω → Set X)
    (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (F : Set X) (q : X → V) (hq : ∀ v, MeasurableSet (q ⁻¹' {v})) :
    Measurable (fun ω => occupied q (F ∪ η ω)) := by
  apply measurable_pi_iff.mpr
  intro v
  have h : MeasurableSet {ω | occupied q (F ∪ η ω) v = false} := by
    have e : {ω | occupied q (F ∪ η ω) v = false} =
        {ω | Disjoint F (q ⁻¹' {v})} ∩ {ω | Disjoint (η ω) (q ⁻¹' {v})} := by
      ext ω
      simp only [Set.mem_ofPred_eq, occupied, decide_eq_false_iff_not, Set.mem_inter_iff,
        ← Set.disjoint_image_left, Set.disjoint_singleton_right, Set.image_union,
        Set.mem_union, not_or]
    rw [e]
    exact (MeasurableSet.const _).inter (hm _ (hq v))
  apply measurable_to_countable'
  rintro (_ | _)
  · exact h
  · change MeasurableSet {ω | occupied q (F ∪ η ω) v = true}
    simpa only [Set.compl_ofPred, Bool.not_eq_false] using h.compl

omit [MeasurableSpace Ω] [MeasurableSpace X] in
private theorem void_preimage (η : Ω → Set X) (F : Set X) (q : X → V) (A : Finset V) :
    (fun ω => occupied q (F ∪ η ω)) ⁻¹' {f | ∀ i ∈ A, f i = false} =
      {ω | Disjoint (q '' F) (A : Set V) ∧ Disjoint (η ω) (q ⁻¹' (A : Set V))} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, occupied, decide_eq_false_iff_not,
    Set.image_union, ← Set.disjoint_image_left, ← Set.disjoint_union_left]
  exact Set.disjoint_right.symm

private theorem measure_fibers (ν : Measure X) [IsFiniteMeasure ν]
    (q : X → V) (hq : ∀ v, MeasurableSet (q ⁻¹' {v})) (A : Finset V) :
    MeasurableSet (q ⁻¹' (A : Set V)) ∧
      ν.real (q ⁻¹' (A : Set V)) = ∑ v ∈ A, ν.real (q ⁻¹' {v}) := by
  have e : q ⁻¹' (A : Set V) = ⋃ v ∈ A, q ⁻¹' {v} := by
    ext x
    simp
  rw [e]
  exact ⟨A.measurableSet_biUnion fun v _ => hq v,
    measureReal_biUnion_finset (Set.pairwiseDisjoint_fiber q A) fun v _ => hq v⟩

/-- Independent site representation of a Poisson cloud with fixed anchors. The hypotheses
specify only the void functional, without any independence or simplicity assumptions. -/
theorem map_occupied (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Ω → Set X) (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (hv : ∀ B : Set X, MeasurableSet B →
      μ.real {ω | Disjoint (η ω) B} = Real.exp (-ν.real B))
    (F : Set X) [Fintype V] (q : X → V) (hq : ∀ v, MeasurableSet (q ⁻¹' {v})) :
    μ.map (fun ω => occupied q (F ∪ η ω)) = law (cellProb ν F q) := by
  apply eq_of_all_false
  intro A
  rw [map_measureReal_apply (measurable_occupied η hm F q hq) (Set.to_countable _).measurableSet,
    void_preimage, law_all_false]
  by_cases h : Disjoint (q '' F) (A : Set V)
  · simp only [h, true_and]
    obtain ⟨hmA, hνA⟩ := measure_fibers ν q hq A
    rw [hv _ hmA, hνA, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hF : v ∉ q '' F := Set.disjoint_right.mp h hv
    simp [cellProb, hF]
  · simp only [h, false_and, Set.ofPred_false, measureReal_empty]
    obtain ⟨v, hv, hA⟩ := Set.not_disjoint_iff.mp h
    exact (Finset.prod_eq_zero (show v ∈ A from hA) (by simp [cellProb, hv])).symm

theorem occupied_law (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Ω → Set X) (hm : ∀ B : Set X, MeasurableSet B → MeasurableSet {ω | Disjoint (η ω) B})
    (hv : ∀ B : Set X, MeasurableSet B →
      μ.real {ω | Disjoint (η ω) B} = Real.exp (-ν.real B))
    (F : Set X) [Fintype V] (q : X → V) (hq : ∀ v, MeasurableSet (q ⁻¹' {v})) :
    ∃ p : V → Set.Icc (0 : ℝ) 1, Measurable (fun ω => occupied q (F ∪ η ω)) ∧
      μ.map (fun ω => occupied q (F ∪ η ω)) = law p :=
  ⟨cellProb ν F q, measurable_occupied η hm F q hq, map_occupied μ ν η hm hv F q hq⟩

end StatMech.Boolean
