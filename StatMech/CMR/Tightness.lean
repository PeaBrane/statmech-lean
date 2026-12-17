module

public import StatMech.CMR.Periodic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Projective

/-! Weak compactness for unbounded coupling arrays with compact marks. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace StatMech.CMR

variable {I M : Type*} [Countable I] [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
  (ρ : ℕ → ProbabilityMeasure ((I → ℝ) × M))

/-- Tightness of each coupling coordinate, uniformly over volumes, suffices for joint
tightness. Correlations among the couplings or with the compact marks are unrestricted. -/
theorem tight_of_couplings
    (ht : ∀ i : I, IsTightMeasureSet (Set.range fun n ↦
      (ρ n : Measure ((I → ℝ) × M)).map (fun z ↦ z.1 i))) :
    IsTightMeasureSet (Set.range fun n ↦ (ρ n : Measure ((I → ℝ) × M))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' I
  choose K hc hk using fun i ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht i) (δ i) (hd i)
  refine ⟨Set.univ.pi K ×ˢ Set.univ, (isCompact_univ_pi hc).prod isCompact_univ, ?_⟩
  rintro _ ⟨n, rfl⟩
  let bad := fun i ↦ (fun z : (I → ℝ) × M ↦ z.1 i) ⁻¹' (K i)ᶜ
  have hsub : (Set.univ.pi K ×ˢ (Set.univ : Set M))ᶜ ⊆ ⋃ i, bad i := by
    intro z hz
    by_contra h
    apply hz
    refine ⟨Set.mem_univ_pi.mpr fun i ↦ ?_, Set.mem_univ _⟩
    by_contra hi
    exact h (Set.mem_iUnion.mpr ⟨i, hi⟩)
  refine (measure_mono hsub).trans ((measure_iUnion_le bad).trans ?_)
  refine (tsum_le_tsum ?_).trans hs.le
  intro i
  have h := hk i _ (Set.mem_range_self n)
  have hm : Measurable (fun z : (I → ℝ) × M ↦ z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  rw [Measure.map_apply hm (hc i).isClosed.measurableSet.compl] at h
  exact h

/-- A fixed marginal law may depend on the coordinate. No moment bound is required. -/
theorem tight_of_fixed_marginals (ξ : I → ProbabilityMeasure ℝ)
    (h : ∀ i n, (ρ n).map (fun z ↦ z.1 i) = ξ i) :
    IsTightMeasureSet (Set.range fun n ↦ (ρ n : Measure ((I → ℝ) × M))) := by
  apply tight_of_couplings
  intro i
  apply (isTightMeasureSet_singleton (μ := (ξ i : Measure ℝ))).subset
  rintro _ ⟨n, rfl⟩
  exact Set.mem_singleton_iff.mpr (congrArg ProbabilityMeasure.toMeasure (h i n))

/-- Any marginal that stabilizes along a convergent sequence is preserved in the weak
limit. In particular one can take the projection onto any fixed finite set of edges. -/
theorem weak_map_of_eventually_eq {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [T2Space (ProbabilityMeasure Y)] {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hw : Tendsto ν atTop (𝓝 μ)) {f : X → Y} (hf : Continuous f) {ξ : ProbabilityMeasure Y}
    (h : ∀ᶠ n in atTop, (ν n).map f = ξ) : μ.map f = ξ := by
  have hm : Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 (μ.map f)) :=
    ((ProbabilityMeasure.continuous_map hf).tendsto μ).comp hw
  exact tendsto_nhds_unique (hm.congr' h) tendsto_const_nhds

/-- Weak convergence of each one-edge marginal is already enough for tightness. -/
theorem tight_of_convergent_marginals (ξ : I → ProbabilityMeasure ℝ)
    (h : ∀ i, Tendsto (fun n ↦ (ρ n).map (fun z ↦ z.1 i)) atTop (𝓝 (ξ i))) :
    IsTightMeasureSet (Set.range fun n ↦ (ρ n : Measure ((I → ℝ) × M))) := by
  apply tight_of_couplings
  intro i
  have hc := (h i).isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  apply (isTightMeasureSet_of_isCompact_closure hc).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨_, Set.mem_range_self n, rfl⟩

variable [TopologicalSpace.MetrizableSpace M] [BorelSpace M]

/-- Extract a weak limit from tight one-coordinate laws and compact marks. -/
theorem weak_subsequence_of_couplings
    (ht : ∀ i : I, IsTightMeasureSet (Set.range fun n ↦
      (ρ n : Measure ((I → ℝ) × M)).map (fun z ↦ z.1 i))) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) :=
  weak_subsequence_of_tight ρ (tight_of_couplings ρ ht)

/-- A subsequential limit exists with the prescribed single-edge disorder laws, even for
unbounded couplings. The finite volumes need not be independent across edges. -/
theorem weak_subsequence_of_fixed_marginals (ξ : I → ProbabilityMeasure ℝ)
    (h : ∀ i n, (ρ n).map (fun z ↦ z.1 i) = ξ i) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) ∧
      ∀ i, μ.map (fun z ↦ z.1 i) = ξ i := by
  obtain ⟨μ, φ, hφ, hw⟩ := weak_subsequence_of_tight ρ (tight_of_fixed_marginals ρ ξ h)
  refine ⟨μ, φ, hφ, hw, fun i ↦ ?_⟩
  exact weak_map_of_eventually_eq hw ((continuous_apply i).comp continuous_fst)
    (.of_forall fun n ↦ h i (φ n))
private theorem map_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

/-- If the disorder marginals on every finite edge set converge to those of a specified law,
a subsequential limit of the marked configurations realizes that full disorder law. -/
theorem weak_subsequence_of_finite_marginals (π : ProbabilityMeasure (I → ℝ))
    (h : ∀ s : Finset I, Tendsto (fun n ↦ (ρ n).map (s.restrict ∘ Prod.fst)) atTop
      (𝓝 (π.map s.restrict))) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) ∧ μ.map Prod.fst = π := by
  have h1 (i : I) : Tendsto (fun n ↦ (ρ n).map (fun z ↦ z.1 i)) atTop
      (𝓝 (π.map (fun z ↦ z i))) := by
    let s : Finset I := {i}
    let j : s := ⟨i, Finset.mem_singleton_self i⟩
    have hc : Continuous (fun z : (↥s → ℝ) ↦ z j) := continuous_apply j
    have ht := ((ProbabilityMeasure.continuous_map hc).tendsto _).comp (h s)
    change Tendsto (fun n ↦ ((ρ n).map (s.restrict ∘ Prod.fst)).map (fun z ↦ z j)) _ _ at ht
    simp only [map_map _ (s.measurable_restrict.comp measurable_fst)
      (measurable_pi_apply j), map_map _ s.measurable_restrict (measurable_pi_apply j)] at ht
    exact ht
  obtain ⟨μ, φ, hφ, hw⟩ :=
    weak_subsequence_of_tight ρ (tight_of_convergent_marginals ρ _ h1)
  refine ⟨μ, φ, hφ, hw, ProbabilityMeasure.toMeasure_injective ?_⟩
  let P := fun s : Finset I ↦ (π : Measure (I → ℝ)).map s.restrict
  apply IsProjectiveLimit.unique (P := P) _ (fun _ ↦ rfl)
  intro s
  have hf : Continuous (s.restrict ∘ (Prod.fst : (I → ℝ) × M → I → ℝ)) :=
    s.continuous_restrict.comp continuous_fst
  have he : μ.map (s.restrict ∘ Prod.fst) = π.map s.restrict :=
    tendsto_nhds_unique (((ProbabilityMeasure.continuous_map hf).tendsto μ).comp hw)
      ((h s).comp hφ.tendsto_atTop)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map s.measurable_restrict measurable_fst]
  exact congrArg ProbabilityMeasure.toMeasure he

/-- For periodic approximations it suffices that every fixed finite set of coupling
coordinates eventually has the prescribed joint law. -/
theorem weak_subsequence_of_local_disorder (π : ProbabilityMeasure (I → ℝ))
    (h : ∀ s : Finset I, ∀ᶠ n in atTop, (ρ n).map (s.restrict ∘ Prod.fst) = π.map s.restrict) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) ∧ μ.map Prod.fst = π := by
  apply weak_subsequence_of_finite_marginals ρ π
  intro s
  exact tendsto_const_nhds.congr' ((h s).mono fun _ hn ↦ hn.symm)

end StatMech.CMR
