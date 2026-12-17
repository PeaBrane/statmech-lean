module

public import StatMech.Analysis.Ergodic
public import StatMech.CMR.Reverse
public import StatMech.CMR.Tightness

/-! Passing shift invariance to a selected law and synchronizing the
spatial averages of the countable family of local tests. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace StatMech.CMR

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [TopologicalSpace.MetrizableSpace Ω] [BorelSpace Ω]
  {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}

/-- A continuous symmetry of the finite joint laws survives a weak limit. -/
theorem stationary_limit (hw : Tendsto ν atTop (𝓝 μ))
    {T : Ω → Ω} (hc : Continuous T)
    (h : ∀ᶠ n in atTop, MeasurePreserving T (ν n).val (ν n).val) :
    MeasurePreserving T μ.val μ.val := by
  have hm : Tendsto (fun n ↦ (ν n).map T) atTop (𝓝 (μ.map T)) :=
    ((ProbabilityMeasure.continuous_map hc).tendsto μ).comp hw
  have he : μ.map T = μ := by
    refine tendsto_nhds_unique (hm.congr' ?_) hw
    filter_upwards [h] with n hn
    exact ProbabilityMeasure.toMeasure_injective hn.map_eq
  exact ⟨hc.measurable, congrArg ProbabilityMeasure.toMeasure he⟩

variable {G J : Type*} [AddGroup G] [Countable G] [DecidableEq G] [Countable J]
  {τ : G → Ω → Ω}

/-- All the translated local observables may use the same boxes. The
subsequence is taken in the spatial averaging parameter after fixing μ.
The thermodynamic sequence ν is unchanged. -/
theorem common_boxes (hw : Tendsto ν atTop (𝓝 μ))
    (hc : ∀ g, Continuous (τ g))
    (h : ∀ g, ∀ᶠ n in atTop, MeasurePreserving (τ g) (ν n).val (ν n).val)
    (ha : ∀ g k, τ k ∘ τ g = τ (g + k)) (h0 : τ 0 = id)
    {B : ℕ → Finset G} (hf : Ergodic.IsFinsetFoelner B atTop)
    (hg : Tendsto (fun n ↦ (B n).card) atTop atTop)
    (F : J → G → Ω → ℝ) (ht : ∀ j x, F j x = F j 0 ∘ τ x)
    (hm : ∀ j, Measurable (F j 0)) (hb : ∀ j ω, |F j 0 ω| ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ (B (φ n)).card) atTop atTop ∧
      ∀ j, ∀ᵐ ω ∂μ.val, Tendsto (fun n ↦ spatialMean (F j) (B (φ n)) ω)
        atTop (𝓝 (μ.val[F j 0 | Ergodic.invariantSigma τ] ω)) := by
  let : IsProbabilityMeasure μ.val := μ.property
  have hu (j) : MemLp (F j 0) 2 μ.val :=
    MemLp.of_bound (hm j).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb j ω)
  obtain ⟨φ, hφ, hh⟩ := Ergodic.exists_subseq_spatialMean_condExp hf
    (fun g ↦ stationary_limit hw (hc g) (h g)) ha h0 hu
  refine ⟨φ, hφ, hg.comp hφ.tendsto_atTop, fun j ↦ ?_⟩
  filter_upwards [hh] with ω hω
  apply (hω j).congr'
  refine .of_forall fun n ↦ ?_
  dsimp only [spatialMean]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ (congrFun (ht j g) ω).symm

end StatMech.CMR
