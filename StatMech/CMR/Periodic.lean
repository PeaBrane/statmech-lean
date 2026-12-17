module

public import StatMech.CMR.Transfer
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Transfer of CMR local tests from weak convergence of probability measures. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace StatMech.CMR

/-- The restriction to finitely many discrete coordinates is itself discrete. This covers
arbitrary tests on the bonds of a fixed finite cluster and its boundary. -/
theorem clopen_cylinder {X I C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [DiscreteTopology C] (s : Finset I) (b : I → X → C) (hb : ∀ i, Continuous (b i))
    (D : Set (↥s → C)) : IsClopen {x | (fun i : s ↦ b i x) ∈ D} :=
  (isClopen_discrete D).preimage (continuous_pi fun i ↦ hb i)

/-- Prokhorov compactness provides a weakly convergent subsequence of tight volume laws. -/
theorem weak_subsequence_of_tight {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (Set.range fun n ↦ (ρ n : Measure X))) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) := by
  have hc : IsCompact (closure (Set.range ρ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext x
    simp [Set.mem_range]
  obtain ⟨μ, _, hμ⟩ := hc.tendsto_subseq (x := ρ)
    (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨μ, hμ⟩

/-- Compact configuration spaces, for example a countable product of compact coordinate
spaces, require no additional tightness argument. -/
theorem weak_subsequence_of_compact {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : ℕ → ProbabilityMeasure X) :
    ∃ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 μ) :=
  CompactSpace.tendsto_subseq ρ

section Shapes

variable {V X : Type*} (r : V) (adj : V → Finset V) (b : V → V → X → Bool)

/-- The component reached from the root by active steps. For an undirected bond configuration
both orientations have the same bit. -/
def blueShape (A : Finset V) : Set X :=
  {ω | {y | Relation.ReflTransGen (fun i j ↦ j ∈ adj i ∧ b i j ω = true) r y} = ↑A}

theorem blueShape_disjoint : Pairwise (Function.onFun Disjoint (blueShape r adj b)) := by
  intro A B h
  apply Set.disjoint_left.mpr
  intro ω hA hB
  exact h (Finset.coe_injective (Eq.trans (Eq.symm hA) hB))

private theorem blueShape_congr {A : Finset V} {ω η : X} (h : ω ∈ blueShape r adj b A)
    (he : ∀ i ∈ A, ∀ j ∈ adj i, b i j ω = b i j η) : η ∈ blueShape r adj b A := by
  let reach := fun ξ ↦ Relation.ReflTransGen (fun i j ↦ j ∈ adj i ∧ b i j ξ = true) r
  have hA (y : V) : reach ω y ↔ y ∈ A := Set.ext_iff.mp h y
  suffices h' : ∀ y, reach η y ↔ reach ω y from Set.ext fun y ↦ (h' y).trans (hA y)
  intro y
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | @tail i j _ hij ih =>
      exact ih.tail ⟨hij.1, (he i ((hA i).mp ih) j hij.1).trans hij.2⟩
  · intro hp
    induction hp with
    | refl => exact .refl
    | @tail i j hi hij ih =>
      exact ih.tail ⟨hij.1, (he i ((hA i).mp hi) j hij.1).symm.trans hij.2⟩

/-- Even on an infinite graph, a fixed finite root component is determined by the finitely
many bits with initial vertex in that component, including all outgoing boundary bonds. -/
theorem blueShape_clopen [TopologicalSpace X] (hb : ∀ i j, Continuous (b i j)) (A : Finset V) :
    IsClopen (blueShape r adj b A) := by
  let bits := fun ω (p : ↥(A.sigma adj)) ↦ b p.val.1 p.val.2 ω
  have hc : IsClopen (bits ⁻¹' (bits '' blueShape r adj b A)) :=
    clopen_cylinder (A.sigma adj) (fun p ↦ b p.1 p.2) (fun p ↦ hb p.1 p.2) _
  have h : bits ⁻¹' (bits '' blueShape r adj b A) = blueShape r adj b A := by
    ext ω
    constructor
    · rintro ⟨η, hη, he⟩
      apply blueShape_congr r adj b hη
      intro i hi j hj
      exact congrFun he ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
    exact fun hω ↦ ⟨ω, hω, rfl⟩
  rwa [h] at hc

end Shapes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}

/-- A bounded continuous observable localized to a clopen cluster event. -/
theorem weak_clopen (hw : Tendsto ν atTop (𝓝 μ)) {s : Set Ω} (hs : IsClopen s)
    {f : Ω → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ ω, |f ω| ≤ B) :
    Tendsto (fun n ↦ ∫ ω in s, f ω ∂(ν n : Measure Ω)) atTop (𝓝 (∫ ω in s, f ω ∂μ)) := by
  have h : ∀ ω, ‖s.indicator f ω‖ ≤ B := by
    intro ω
    by_cases hω : ω ∈ s
    · simpa [hω] using hb ω
    simpa [hω] using (abs_nonneg (f ω)).trans (hb ω)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup _ (hs.continuous_indicator hf) B h
  simp_rw [← integral_indicator hs.isOpen.measurableSet]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw F

private theorem integral_sign (ρ : ProbabilityMeasure Ω) (s : Set Ω)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ ω, f ω = 1 ∨ f ω = -1) :
    ∫ ω in s, f ω ∂ρ = (ρ : Measure Ω).real (s ∩ {ω | 0 < f ω}) -
      (ρ : Measure Ω).real (s ∩ {ω | f ω < 0}) := by
  have hp := (isOpen_lt continuous_const hf : IsOpen {ω | 0 < f ω}).measurableSet
  have hn := (isOpen_lt hf continuous_const : IsOpen {ω | f ω < 0}).measurableSet
  have he : f = fun ω ↦ {ω | 0 < f ω}.indicator (1 : Ω → ℝ) ω -
      {ω | f ω < 0}.indicator (1 : Ω → ℝ) ω := by
    funext ω
    rcases hb ω with h | h <;> norm_num [Set.indicator, h]
  have h1 : Integrable (1 : Ω → ℝ) ((ρ : Measure Ω).restrict s) := integrable_const _
  conv_lhs => rw [he]
  rw [integral_sub (h1.indicator hp) (h1.indicator hn), setIntegral_indicator hp,
    setIntegral_indicator hn]
  simp

variable [HasOuterApproxClosed Ω]

/-- A bounded sign observable can be integrated over any continuity set for the weak limit. -/
theorem weak_sign (hw : Tendsto ν atTop (𝓝 μ)) {s : Set Ω}
    (hs : (μ : Measure Ω) (frontier s) = 0)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ ω, f ω = 1 ∨ f ω = -1) :
    Tendsto (fun n ↦ ∫ ω in s, f ω ∂(ν n : Measure Ω)) atTop (𝓝 (∫ ω in s, f ω ∂μ)) := by
  have hz : (μ : Measure Ω) {ω | f ω = 0} = 0 := by
    have hempty : {ω | f ω = 0} = ∅ := by
      ext ω
      rcases hb ω with h | h <;> simp [h]
    simp [hempty]
  have ht (t : Set Ω) (h : frontier t ⊆ {ω | f ω = 0}) :
      Tendsto (fun n ↦ (ν n : Measure Ω).real (s ∩ t)) atTop
        (𝓝 ((μ : Measure Ω).real (s ∩ t))) := by
    have he : (μ : Measure Ω) (frontier (s ∩ t)) = 0 := by
      apply measure_mono_null (frontier_inter_subset s t)
      exact measure_union_null (measure_mono_null Set.inter_subset_left hs)
        (measure_mono_null (Set.inter_subset_right.trans h) hz)
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw he)
  simp_rw [integral_sign _ _ hf hb]
  refine (ht _ ?_).sub (ht _ (frontier_lt_subset_eq hf continuous_const))
  exact fun _ h ↦ (frontier_lt_subset_eq continuous_const hf h).symm

/-- A continuous incident strength need not have a continuous distribution. A cutoff at any
nonatom gives the required convergence. -/
theorem weak_cutoff (hw : Tendsto ν atTop (𝓝 μ)) {g : Ω → ℝ} (hg : Continuous g) {M : ℝ}
    (hz : (μ : Measure Ω) {ω | g ω = M} = 0)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ ω, f ω = 1 ∨ f ω = -1) :
    Tendsto (fun n ↦ ∫ ω in {ω | g ω ≤ M}, f ω ∂(ν n : Measure Ω)) atTop
      (𝓝 (∫ ω in {ω | g ω ≤ M}, f ω ∂μ)) :=
  weak_sign hw (measure_mono_null (frontier_le_subset_eq hg continuous_const) hz) hf hb

/-- A sequence of finite-volume laws and its weak limit. For the finite-volume identities,
each fixed set of marked vertices must be represented once the volume is large enough.
No convergence of local expectations is part of these data. -/
structure Periodic (V : Type*) (ν : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω) where
  weak : Tendsto ν atTop (𝓝 μ)
  root : V
  inv : MeasurableSpace Ω
  sub : inv ≤ mΩ
  q : V → Ω → ℝ
  continuous_q : ∀ y, Continuous (q y)
  binary : ∀ y ω, q y ω = 1 ∨ q y ω = -1
  box : ℕ → Finset V
  growing : Tendsto (fun n ↦ (box n).card) atTop atTop
  spatial : ∀ᵐ ω ∂μ.val, Tendsto (fun n ↦ spatialMean q (box n) ω) atTop
    (𝓝 (μ.val[q root | inv] ω))
  adj : V → Finset V
  blue : V → V → Ω → Bool
  continuous_blue : ∀ i j, Continuous (blue i j)
  g : Ω → ℝ
  continuous_g : Continuous g
  regions : ∀ A y, y ∉ A → ∃ v : ℕ → Volume ClusterSample,
    (∀ n, (v n).integrable ClusterSample.overlap) ∧
    ∀ᶠ n in atTop, (v n).average ClusterSample.overlap =
      ∫ ω in blueShape root adj blue A, q y ω * q root ω ∂(ν n).val
  stars : ∀ y, y ≠ root → ∃ v : ℕ → Volume StarSample,
    (∀ n, (v n).integrable StarSample.singleton) ∧
    (∀ᶠ n in atTop, (v n).average StarSample.singleton =
      ∫ ω in blueShape root adj blue {root}, q y ω * q root ω ∂(ν n).val) ∧
    ∀ M : ℝ, 0 < M →
      (∀ n, (v n).integrable (fun S ↦ S.truncated M)) ∧
      ∀ᶠ n in atTop, (v n).average (fun S ↦ S.truncated M) =
        ∫ ω in {ω | g ω ≤ M}, q y ω * q root ω ∂(ν n).val

namespace Periodic

variable {V : Type*} (P : Periodic V ν μ)

def cluster : Finset V → Set Ω := blueShape P.root P.adj P.blue

omit [HasOuterApproxClosed Ω] in
theorem clopen (A : Finset V) : IsClopen (P.cluster A) :=
  blueShape_clopen P.root P.adj P.blue P.continuous_blue A

omit [HasOuterApproxClosed Ω] in
theorem disjoint : Pairwise (Function.onFun Disjoint P.cluster) :=
  blueShape_disjoint P.root P.adj P.blue

omit [HasOuterApproxClosed Ω] in
theorem sign_pair (y : V) (ω : Ω) :
    P.q y ω * P.q P.root ω = 1 ∨ P.q y ω * P.q P.root ω = -1 := by
  rcases P.binary y ω with h | h <;> rcases P.binary P.root ω with k | k <;> simp [h, k]

omit [HasOuterApproxClosed Ω] in
theorem cluster_test (A : Finset V) (y : V) :
    Tendsto (fun n ↦ ∫ ω in P.cluster A, P.q y ω * P.q P.root ω ∂(ν n).val) atTop
      (𝓝 (∫ ω in P.cluster A, P.q y ω * P.q P.root ω ∂μ)) := by
  apply weak_clopen (B := 1) P.weak (P.clopen A) ((P.continuous_q y).mul (P.continuous_q P.root))
  intro ω
  rcases P.sign_pair y ω with h | h <;> simp [h]

/-- Weak convergence supplies all limits of cluster and truncated overlap tests. -/
def selection : Selection V (μ : Measure Ω) where
  root := P.root
  inv := P.inv
  sub := P.sub
  q := P.q
  meas y := (P.continuous_q y).measurable
  bound y ω := by rcases P.binary y ω with h | h <;> simp [h]
  box := P.box
  growing := P.growing
  spatial := P.spatial
  cluster := P.cluster
  event A := (P.clopen A).isOpen.measurableSet
  disjoint := P.disjoint
  g := P.g
  measurable_g := P.continuous_g.measurable
  regions A y hy := by
    obtain ⟨v, hi, hv⟩ := P.regions A y hy
    exact ⟨v, hi, (P.cluster_test A y).congr' (hv.mono fun _ h ↦ h.symm)⟩
  stars y hy := by
    obtain ⟨v, hi, hv, hc⟩ := P.stars y hy
    refine ⟨v, hi, (P.cluster_test {P.root} y).congr' (hv.mono fun _ h ↦ h.symm), ?_⟩
    intro M hM hz
    obtain ⟨hj, hw⟩ := hc M hM
    exact ⟨hj, (weak_cutoff P.weak P.continuous_g hz
      ((P.continuous_q y).mul (P.continuous_q P.root)) (P.sign_pair y)).congr'
        (hw.mono fun _ h ↦ h.symm)⟩

end Periodic

end StatMech.CMR
