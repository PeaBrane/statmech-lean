module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Mean ergodic theorem for finite Følner averages

The averaging sets can live in any additive group, including a multidimensional lattice.
The proof uses the closed subspace of vectors whose averages vanish. Its orthogonal
complement consists of invariant vectors since all coboundaries have vanishing averages.
The action only needs to be contractive.
-/

@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology

namespace StatMech.Ergodic

variable {G ι : Type*} {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- The joint fixed space of a family of operators. -/
def fixed (U : G → E →L[𝕜] E) : Submodule 𝕜 E :=
  ⨅ g, (U g).eqLocus (1 : E →L[𝕜] E)

theorem mem_fixed {U : G → E →L[𝕜] E} {x : E} :
    x ∈ fixed U ↔ ∀ g, U g x = x :=
  Submodule.mem_iInf _

instance [CompleteSpace E] (U : G → E →L[𝕜] E) : CompleteSpace (fixed U) := by
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  rw [fixed, Submodule.coe_iInf]
  exact isClosed_iInter fun g ↦ (U g).isClosed_eqLocus 1

/-- Average of the translates, with value zero on the empty set. -/
def orbitAverage (U : G → E →L[𝕜] E) (S : Finset G) : E →L[𝕜] E :=
  (S.card : 𝕜)⁻¹ • ∑ g ∈ S, U g

theorem orbitAverage_apply (U : G → E →L[𝕜] E) (S : Finset G) (x : E) :
    orbitAverage U S x = (S.card : 𝕜)⁻¹ • ∑ g ∈ S, U g x := by
  simp [orbitAverage]

private theorem orbitSum_le {U : G → E →L[𝕜] E} (hc : ∀ g x, ‖U g x‖ ≤ ‖x‖)
    (S : Finset G) (x : E) : ‖∑ g ∈ S, U g x‖ ≤ S.card * ‖x‖ := by
  simpa using norm_sum_le_of_le S (f := fun g ↦ U g x) (n := fun _ ↦ ‖x‖)
    (fun g _ ↦ hc g x)

theorem orbitAverage_lipschitz {U : G → E →L[𝕜] E} (hc : ∀ g x, ‖U g x‖ ≤ ‖x‖)
    (S : Finset G) : LipschitzWith 1 (orbitAverage U S) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, orbitAverage_apply, norm_smul, norm_inv,
    RCLike.norm_natCast, NNReal.coe_one, one_mul]
  by_cases h : S.card = 0
  · simp [h]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (orbitSum_le hc S _)

theorem orbitAverage_fixed {U : G → E →L[𝕜] E} {S : Finset G} (hs : S.Nonempty)
    {x : E} (hx : x ∈ fixed U) : orbitAverage U S x = x := by
  have h : (S.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hs)
  simp only [orbitAverage_apply, mem_fixed.mp hx, sum_const, ← Nat.cast_smul_eq_nsmul 𝕜,
    inv_smul_smul₀ h]

variable [AddGroup G] [DecidableEq G]

/-- Relative size of the symmetric difference with the right translate by `g`. -/
def boundaryRatio (S : Finset G) (g : G) : ℝ :=
  (S.card : ℝ)⁻¹ * (((S.image (· + g) \ S).card : ℝ) + (S \ S.image (· + g)).card)

/-- Discrete right Følner condition along a filter, with eventually nonempty windows. -/
structure IsFinsetFoelner (S : ι → Finset G) (l : Filter ι) : Prop where
  nonempty : ∀ᶠ i in l, (S i).Nonempty
  boundary : ∀ g, Tendsto (fun i ↦ boundaryRatio (S i) g) l (𝓝 0)

open scoped Pointwise symmDiff in
/-- Mathlib's additive Følner condition for counting measure implies the finite-window
condition on commutative groups, where right and left translates coincide. -/
theorem IsFinsetFoelner.of_isAddFoelner {A : Type*} [AddCommGroup A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {B : ι → Finset A} {l : Filter ι}
    (h : IsAddFoelner A Measure.count l (fun i ↦ (B i : Set A))) :
    IsFinsetFoelner B l where
  nonempty := by
    filter_upwards [h.eventually_meas_ne_zero] with i hi
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hi
  boundary g := by
    have he (S : Finset A) : g +ᵥ (S : Set A) = ↑(S.image (· + g)) := by
      rw [← Set.image_vadd, Finset.coe_image]
      simp only [vadd_eq_add, add_comm g]
    have hd (S T : Finset A) : Disjoint (S \ T) (T \ S) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (h.tendsto_meas_vadd_symmDiff g)
    simpa only [Function.comp_def, he, ← Finset.coe_symmDiff, ENNReal.toReal_div,
      Measure.count_apply_finset, ENNReal.toReal_natCast, ENNReal.toReal_zero,
      Finset.symmDiff_def, card_union_of_disjoint (hd _ _),
      Nat.cast_add (R := ℝ), div_eq_inv_mul,
      boundaryRatio] using ht

/-- Finite boundary estimate for a single coboundary. -/
theorem norm_orbitAverage_sub_le {U : G → E →L[𝕜] E} (hc : ∀ g x, ‖U g x‖ ≤ ‖x‖)
    (ha : ∀ g h x, U g (U h x) = U (g + h) x) (S : Finset G) (h : G) (x : E) :
    ‖orbitAverage U S (U h x - x)‖ ≤ boundaryRatio S h * ‖x‖ := by
  have hi : Set.InjOn (· + h) (↑S : Set G) := fun _ _ _ _ he ↦ add_right_cancel he
  rw [orbitAverage_apply, norm_smul, norm_inv, RCLike.norm_natCast, boundaryRatio,
    mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [map_sub, ha, sum_sub_distrib]
  rw [← sum_image (f := fun g ↦ U g x) hi, ← sum_sdiff_sub_sum_sdiff]
  exact (norm_sub_le _ _).trans (add_le_add (orbitSum_le hc _ x) (orbitSum_le hc _ x))

variable {S : ι → Finset G} {l : Filter ι}

/-- Mean ergodic theorem along arbitrary finite right Følner windows.
For unitary translations one can use norm preservation for `hc`. -/
theorem tendsto_orbitAverage [CompleteSpace E] (hs : IsFinsetFoelner S l)
    {U : G → E →L[𝕜] E} (hc : ∀ g x, ‖U g x‖ ≤ ‖x‖)
    (ha : ∀ g h x, U g (U h x) = U (g + h) x) (x : E) :
    Tendsto (fun i ↦ orbitAverage U (S i) x) l (𝓝 ((fixed U).starProjection x)) := by
  let A := fun i ↦ orbitAverage U (S i)
  let Z : Submodule 𝕜 E :=
    { carrier := {y | Tendsto (fun i ↦ A i y) l (𝓝 0)}
      zero_mem' := by simp [tendsto_const_nhds]
      add_mem' := fun {y z} hy hz ↦ by
        simpa only [Set.mem_ofPred_eq, map_add, add_zero] using
          (show Tendsto (fun i ↦ A i y) l (𝓝 0) from hy).add
            (show Tendsto (fun i ↦ A i z) l (𝓝 0) from hz)
      smul_mem' := fun c y hy ↦ by
        simpa only [Set.mem_ofPred_eq, map_smul, smul_zero] using
          (show Tendsto (fun i ↦ A i y) l (𝓝 0) from hy).const_smul c }
  have hclosed : IsClosed (Z : Set E) :=
    (LipschitzWith.uniformEquicontinuous (fun i y ↦ A i y) 1
      (fun i ↦ orbitAverage_lipschitz hc (S i))).equicontinuous.isClosed_setOfPred_tendsto
        continuous_const
  let _ : CompleteSpace Z := hclosed.completeSpace_coe
  have horth : Zᗮ ≤ fixed U := by
    intro y hy
    apply mem_fixed.mpr
    intro g
    have hdiff : U g y - y ∈ Z := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ norm_orbitAverage_sub_le hc ha (S i) g y)
        (by simpa using (hs.boundary g).mul_const ‖y‖)
    have hi := (Z.mem_orthogonal y).mp hy _ hdiff
    rw [inner_sub_left, sub_eq_zero] at hi
    exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜) (hc g y) (by simp [hi])
  have hsub := Submodule.orthogonal_le horth
  rw [Submodule.orthogonal_orthogonal] at hsub
  let p := (fixed U).starProjection x
  have hz : Tendsto (fun i ↦ A i (x - p)) l (𝓝 0) :=
    hsub (Submodule.sub_starProjection_mem_orthogonal x)
  have hp : p ∈ fixed U := ((fixed U).orthogonalProjectionOnto x).property
  have hp' : Tendsto (fun i ↦ A i p) l (𝓝 p) :=
    tendsto_const_nhds.congr' (hs.nonempty.mono fun i h ↦ (orbitAverage_fixed h hp).symm)
  simpa only [A, map_sub, sub_add_cancel, zero_add] using hz.add hp'

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- One almost-everywhere convergent subsequence for a countable family of L² limits.
The subsequence is chosen before the sample point. -/
theorem exists_subseq_tendsto_ae [Countable J]
    {f : J → ℕ → Lp ℝ 2 μ} {p : J → Lp ℝ 2 μ}
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 (p j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun n ↦ f j (φ n) ω) atTop (𝓝 (p j ω)) := by
  classical
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  have h : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ j ∈ F n, ‖f j k - p j‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    rw [eventually_all_finset]
    exact fun j _ ↦ (tendsto_iff_norm_sub_tendsto_zero.mp (hf j)).eventually
      (ge_mem_nhds (by positivity))
  obtain ⟨φ, hφ, hfast⟩ := extraction_forall_of_eventually h
  refine ⟨φ, hφ, ae_all_iff.mpr fun j ↦ ?_⟩
  let d := fun n ↦ f j (φ n) - p j
  have hsum : Summable (fun n ↦ ‖d n‖) := by
    apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hF.eventually (eventually_ge_atTop {j})] with n hn
    rw [norm_norm]
    exact hfast n j (hn (mem_singleton_self _))
  have hpoint := Lp.hasSum_coeFn_tsum (f := d)
    (by simpa only [ofReal_norm] using hsum.tsum_ofReal_ne_top)
  have he : ∀ᵐ ω ∂μ, ∀ n, d n ω = f j (φ n) ω - p j ω :=
    ae_all_iff.mpr fun n ↦ Lp.coeFn_sub _ _
  filter_upwards [hpoint, he] with ω hω heω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [heω, norm_zero] using hω.summable.tendsto_atTop_zero.norm

/-- The joint invariant σ-algebra of a family of shifts. -/
@[instance_reducible] def invariantSigma (τ : G → Ω → Ω) : MeasurableSpace Ω :=
  ⨅ g, MeasurableSpace.invariants (τ g)

omit [DecidableEq G] in
theorem invariantSigma_le (τ : G → Ω → Ω) : invariantSigma τ ≤ mΩ :=
  (iInf_le _ (0 : G)).trans (MeasurableSpace.invariants_le _)

variable {τ : G → Ω → Ω}

/-- Pullback action on real L² of a stationary law. -/
def koopman (hμ : ∀ g, MeasurePreserving (τ g) μ μ) (g : G) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (τ g) (hμ g)).toContinuousLinearMap

omit [DecidableEq G] in
/-- A joint fixed L² class has a representative strictly invariant under every shift.
Countability lets us discard a single null set before testing all translations. -/
theorem fixed_koopman [Countable G] (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (ha : ∀ g h, τ h ∘ τ g = τ (g + h)) (h0 : τ 0 = id) :
    fixed (koopman hμ) = lpMeas ℝ ℝ (invariantSigma τ) 2 μ := by
  ext f
  rw [mem_fixed, mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro hf
    let u := (Lp.aestronglyMeasurable f).mk f
    have hu : Measurable u := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have he : ⇑f =ᵐ[μ] u := (Lp.aestronglyMeasurable f).ae_eq_mk
    let A := {ω | ∀ g, u (τ g ω) = u ω}
    have hA : MeasurableSet A := by
      simp only [A, Set.ofPred_forall]
      exact MeasurableSet.iInter fun g ↦ measurableSet_eq_fun (hu.comp (hμ g).measurable) hu
    have hfull : ∀ᵐ ω ∂μ, ω ∈ A := by
      apply ae_all_iff.mpr
      intro g
      have hc : ⇑(koopman hμ g f) =ᵐ[μ] ⇑f ∘ τ g := Lp.coeFn_compMeasurePreserving f (hμ g)
      rw [hf g] at hc
      exact ((hμ g).quasiMeasurePreserving.ae_eq_comp he).symm.trans (hc.symm.trans he)
    have hinv (g : G) : (A.indicator u) ∘ τ g = A.indicator u := by
      funext ω
      have hc (h : G) : τ h (τ g ω) = τ (g + h) ω := congrFun (ha g h) ω
      have hm : τ g ω ∈ A ↔ ω ∈ A := by
        constructor
        · intro h k
          have h' (r : G) : u (τ (g + r) ω) = u (τ g ω) := (congrArg u (hc r)).symm.trans (h r)
          have hz := h' (-g)
          simpa [h0] using (h' (-g + k)).trans hz.symm
        · intro h k
          rw [hc]
          exact (h (g + k)).trans (h g).symm
      by_cases h : ω ∈ A
      · simp [hm.mpr h, h, h g]
      · simp [mt hm.mp h, h]
    have hmeas : Measurable[invariantSigma τ] (A.indicator u) := by
      apply Measurable.of_comap_le
      apply le_iInf
      intro g
      exact (MeasurableSpace.measurable_invariants_dom.mpr
        ⟨hu.indicator hA, fun _ _ ↦ by rw [hinv g]⟩).comap_le
    refine ⟨A.indicator u, hmeas.stronglyMeasurable, he.trans ?_⟩
    filter_upwards [hfull] with ω hω using (Set.indicator_of_mem hω u).symm
  · rintro ⟨u, hu, he⟩ g
    have hm : Measurable[MeasurableSpace.invariants (τ g)] u :=
      hu.measurable.mono (iInf_le _ g) le_rfl
    have hc : ⇑(koopman hμ g f) =ᵐ[μ] ⇑f ∘ τ g := Lp.coeFn_compMeasurePreserving f (hμ g)
    apply Lp.ext
    refine hc.trans (((hμ g).quasiMeasurePreserving.ae_eq_comp he).trans ?_)
    rw [MeasurableSpace.comp_eq_of_measurable_invariants hm]
    exact he.symm

/-- For a measure-preserving right action of a countable group, the mean ergodic limit
is the conditional expectation on the joint invariant σ-algebra. -/
theorem tendsto_orbitAverage_condExp [Countable G] (hs : IsFinsetFoelner S l)
    (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (ha : ∀ g h, τ h ∘ τ g = τ (g + h)) (h0 : τ 0 = id) (f : Lp ℝ 2 μ) :
    Tendsto (fun i ↦ orbitAverage (koopman hμ) (S i) f) l
      (𝓝 (condExpL2 ℝ ℝ (invariantSigma_le τ) f : Lp ℝ 2 μ)) := by
  have hc : ∀ g x, ‖koopman hμ g x‖ ≤ ‖x‖ :=
    fun g x ↦ (Lp.norm_compMeasurePreserving x (hμ g)).le
  have hu (g h : G) (x : Lp ℝ 2 μ) :
      koopman hμ g (koopman hμ h x) = koopman hμ (g + h) x := by
    refine (Lp.compMeasurePreserving_comp_apply x (hμ h) (hμ g)).symm.trans ?_
    simp only [koopman, ha]
    rfl
  let _ : Fact (invariantSigma τ ≤ mΩ) := ⟨invariantSigma_le τ⟩
  have hp : (fixed (koopman hμ)).starProjection =
      (lpMeas ℝ ℝ (invariantSigma τ) 2 μ).starProjection := by
    congr 1
    exact fixed_koopman hμ ha h0
  have h := tendsto_orbitAverage hs hc hu f
  rw [hp] at h
  exact h

omit [AddGroup G] [DecidableEq G] in
private theorem orbitAverage_koopman_ae (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    {u : Ω → ℝ} (hu : MemLp u 2 μ) (B : Finset G) :
    ⇑(orbitAverage (koopman hμ) B (hu.toLp u)) =ᵐ[μ]
      fun ω ↦ (∑ g ∈ B, u (τ g ω)) / B.card := by
  rw [orbitAverage_apply]
  have he : ∀ᵐ ω ∂μ, ∀ g ∈ B, koopman hμ g (hu.toLp u) ω = u (τ g ω) := by
    rw [eventually_all_finset]
    exact fun g _ ↦ (Lp.coeFn_compMeasurePreserving (hu.toLp u) (hμ g)).trans
      ((hμ g).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_fun_finsetSum B (fun g ↦ koopman hμ g (hu.toLp u)), he]
    with ω hs hω
  simp only [Pi.smul_apply, smul_eq_mul, hs, div_eq_inv_mul]
  rw [sum_congr rfl hω]

/-- One deterministic subsequence of the original boxes works almost surely for every
observable in a countable family. No ergodicity or integrability beyond L² is needed. -/
theorem exists_subseq_spatialMean_condExp [Countable G] [Countable J] [IsFiniteMeasure μ]
    {B : ℕ → Finset G} (hs : IsFinsetFoelner B atTop)
    (hμ : ∀ g, MeasurePreserving (τ g) μ μ)
    (ha : ∀ g h, τ h ∘ τ g = τ (g + h)) (h0 : τ 0 = id)
    {u : J → Ω → ℝ} (hu : ∀ j, MemLp (u j) 2 μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun n ↦ (∑ g ∈ B (φ n), u j (τ g ω)) / (B (φ n)).card) atTop
        (𝓝 (μ[u j | invariantSigma τ] ω)) := by
  obtain ⟨φ, hφ, ht⟩ := exists_subseq_tendsto_ae
    (fun j ↦ tendsto_orbitAverage_condExp hs hμ ha h0 ((hu j).toLp _))
  refine ⟨φ, hφ, ae_all_iff.mpr fun j ↦ ?_⟩
  have he := ae_all_iff.mpr fun n ↦ orbitAverage_koopman_ae hμ (hu j) (B (φ n))
  filter_upwards [ht, he, (hu j).condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariantSigma_le τ)]
    with ω hω heω hp
  rw [← hp]
  exact (hω j).congr' (Eventually.of_forall heω)

end StatMech.Ergodic
