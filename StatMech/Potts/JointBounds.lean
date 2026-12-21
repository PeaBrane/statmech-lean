module

public import StatMech.Potts.MovingMesh
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Integration of joint spin kernels

We integrate the infinite-volume moment at each mesh, then send the mesh to zero.
On separated compacts arbitrary integrable weights are allowed. Evaluating the test
on the lattice gives an exact series over site tuples with cell volume to the power
of the number of insertions. For tests meeting the diagonals, we distinguish
coincidence of continuum marks from coincidence of their lattice representatives.
The latter requires estimates, as in the mixed-moment proof of Theorem 3(b).
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

variable {n : ℕ} {a : ℕ → ℝ} {ha : ∀ k, 0 < a k} {s : Fin n → Bool}
  {μ : Measure (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

private theorem measurable_cells (k : ℕ) : Measurable (fun x : Fin n → ℂ ↦ cell k ∘ x) := by
  have hc : Measurable (cell k) :=
    (Complex.continuous_re.measurable.const_mul (k + 1 : ℝ)).floor.prodMk
      (Complex.continuous_im.measurable.const_mul (k + 1 : ℝ)).floor
  exact Measurable.of_eval fun i ↦ hc.comp (measurable_pi_apply i)

/-- A joint observation of the snapped sites is measurable even if the observation
on continuum tuples has no regularity. -/
theorem measurable_snap_apply (k : ℕ) {E : Type*} [MeasurableSpace E] (g : (Fin n → ℂ) → E) :
    Measurable (fun x : Fin n → ℂ ↦ g (squareSnap k ∘ x)) :=
  (measurable_of_countable (fun p : Fin n → ℤ × ℤ ↦ g (squarePoint k ∘ p))).comp
    (measurable_cells k)

/-- Measurability includes tuples whose marked sites coincide at this mesh. -/
theorem measurable_volumeLimit (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (k : ℕ) (s : Fin n → Bool) :
    Measurable (volumeLimit (mesh a ha k) n s) := by
  simpa only [volume_snap] using measurable_snap_apply k (volumeLimit (mesh a ha k) n s)

/-- The continuum coincidence set is Lebesgue null in every arity. -/
theorem ae_injective_volume : ∀ᵐ x : Fin n → ℂ, Function.Injective x := by
  suffices ∀ᵐ x : Fin n → ℂ, ∀ i j, x i = x j → i = j from
    this.mono fun _ hx _ _ he ↦ hx _ _ he
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact .of_forall fun _ _ ↦ hij
  let L := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i - LinearMap.proj j
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hx : (fun t ↦ if t = j then (1 : ℂ) else 0) ∈ LinearMap.ker L := by
      rw [h]
      exact Submodule.mem_top
    simp [LinearMap.mem_ker, L, hij] at hx
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hL)
  intro x hx
  change x i - x j = 0
  exact sub_eq_zero.mpr (by simpa [hij] using hx)

/-- Absolute integrability at every mesh and in the limit, with convergence in
integrated absolute error and of the complex pairings. -/
structure SmearedLimit (μ : Measure (Fin n → ℂ)) (u : ℕ → (Fin n → ℂ) → ℂ)
    (v : (Fin n → ℂ) → ℂ) : Prop where
  integrable_mesh : ∀ k, Integrable (u k) μ
  integrable_limit : Integrable v μ
  error : Tendsto (fun k ↦ ∫ x, ‖u k x - v x‖ ∂μ) atTop (𝓝 0)
  integral : Tendsto (fun k ↦ ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, v x ∂μ))

private theorem smearedLimit_of_dominated {u : ℕ → (Fin n → ℂ) → ℂ} {v : (Fin n → ℂ) → ℂ}
    {b : (Fin n → ℂ) → ℝ} (hm : ∀ k, AEStronglyMeasurable (u k) μ) (hb : Integrable b μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖u k x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) : SmearedLimit μ u v := by
  have hv : Integrable v μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ hm ht,
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hle ht⟩
  refine ⟨fun k ↦ hb.mono' (hm k) (hle k), hv, ?_,
    tendsto_integral_of_dominated_convergence b hm hb hle ht⟩
  have hl : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ‖u k x - v x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ht] with x hx
    simpa using (hx.sub_const (v x)).norm
  have he : ∀ k, ∀ᵐ x ∂μ, ‖‖u k x - v x‖‖ ≤ b x + ‖v x‖ := by
    intro k
    filter_upwards [hle k] with x hx
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add_left hx _)
  simpa using tendsto_integral_of_dominated_convergence (fun x ↦ b x + ‖v x‖)
    (fun k ↦ ((hm k).sub hv.aestronglyMeasurable).norm) (hb.add hv.norm) he hl

private theorem SmearedLimit.perturb {u g : ℕ → (Fin n → ℂ) → ℂ}
    {r : ℕ → (Fin n → ℂ) → ℝ} (h : SmearedLimit μ u f)
    (hm : ∀ k, AEStronglyMeasurable (g k) μ) (hr : ∀ k, Integrable (r k) μ)
    (hzero : Tendsto (fun k ↦ ∫ x, r k x ∂μ) atTop (𝓝 0))
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖u k x - g k x‖ ≤ r k x) : SmearedLimit μ g f := by
  have hd (k) : Integrable (u k - g k) μ :=
    (hr k).mono' ((h.integrable_mesh k).aestronglyMeasurable.sub (hm k)) (hle k)
  have hg (k) : Integrable (g k) μ := by simpa using (h.integrable_mesh k).sub (hd k)
  refine ⟨hg, h.integrable_limit, ?_, h.integral.congr_dist ?_⟩
  · have ht := hzero.add h.error
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hu : Integrable (fun x ↦ ‖u k x - f x‖) μ :=
      ((h.integrable_mesh k).sub h.integrable_limit).norm
    rw [← integral_add (hr k) hu]
    refine integral_mono_ae ((hg k).sub h.integrable_limit).norm ((hr k).add hu) ?_
    filter_upwards [hle k] with x hx
    rw [norm_sub_rev] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub (g k x) (u k x) (f x)).trans (add_le_add_left hx _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ dist_nonneg) fun k ↦ ?_
  rw [dist_eq_norm, ← integral_sub (h.integrable_mesh k) (hg k)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hd k).norm (hr k) (hle k))

/-- Pair the joint moment with any integrable weight on a compact where the mesh
convergence is uniform and the limit continuous. The measure may have atoms. -/
theorem smeared_on_compact {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hu : TendstoUniformlyOn (fun k ↦ volumeLimit (mesh a ha k) n s) f atTop K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) {w : (Fin n → ℂ) → ℂ} (hw : Integrable w μ) :
    SmearedLimit μ (fun k x ↦ w x * volumeLimit (mesh a ha k) n s x) (fun x ↦ w x * f x) := by
  obtain ⟨C, hC⟩ := bound_on_compact hK hf hu
  refine smearedLimit_of_dominated
    (fun k ↦ hw.aestronglyMeasurable.mul (measurable_volumeLimit a ha k s).aestronglyMeasurable)
    (hw.norm.mul_const C) ?_ ?_
  · intro k
    filter_upwards [hμ] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC k x hx) (norm_nonneg _)
  exact hμ.mono fun x hx ↦ (hu.tendsto_at hx).const_mul (w x)

/-- Pointwise convergence at distinct continuum marks suffices for varying tests if
their products with the kernels have a common integrable bound. This bound includes
all rounded coincidences on sets of positive measure. -/
theorem smeared_of_dominated
    (h : ∀ x, Function.Injective x →
      Tendsto (fun k ↦ volumeLimit (mesh a ha k) n s x) atTop (𝓝 (f x)))
    (hμ : ∀ᵐ x ∂μ, Function.Injective x)
    {w : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ} {b : (Fin n → ℂ) → ℝ}
    (hw : ∀ k, AEStronglyMeasurable (w k) μ)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun k ↦ w k x) atTop (𝓝 (g x))) (hb : Integrable b μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖w k x * volumeLimit (mesh a ha k) n s x‖ ≤ b x) :
    SmearedLimit μ (fun k x ↦ w k x * volumeLimit (mesh a ha k) n s x)
      (fun x ↦ g x * f x) := by
  refine smearedLimit_of_dominated
    (fun k ↦ (hw k).mul (measurable_volumeLimit a ha k s).aestronglyMeasurable) hb hle ?_
  filter_upwards [hμ, hg] with x hx ht using ht.mul (h x hx)

private theorem dist_snap_le (k : ℕ) (x : Fin n → ℂ) : dist x (squareSnap k ∘ x) ≤ 2 := by
  have h (t : ℝ) : |t - (⌊(k + 1 : ℝ) * t⌋ : ℝ) / (k + 1 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg, sub_le_comm, le_div_iff₀ (by positivity)]
    · linarith [Int.lt_floor_add_one ((k + 1 : ℝ) * t), Nat.cast_nonneg (α := ℝ) k]
    rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm t]
    exact Int.floor_le _
  refine (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr fun i ↦ ?_
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa only [Function.comp_apply, squareSnap, squarePoint, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, add_zero, zero_add, one_add_one_eq_two] using
      add_le_add (h (x i).re) (h (x i).im)

/-- A compactly supported test may itself be evaluated on the lattice.
Only local finiteness of the measure is needed, even if it charges the diagonals.
The uniform estimate applies at the snapped tuple, where the test can be nonzero. -/
theorem smeared_snap_on_compact [IsLocallyFiniteMeasure μ]
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hu : TendstoUniformlyOn (fun k ↦ volumeLimit (mesh a ha k) n s) f atTop K)
    {w : (Fin n → ℂ) → ℂ} (hw : Continuous w) (hwK : Function.support w ⊆ K) :
    SmearedLimit μ (fun k x ↦ w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x)
      (fun x ↦ w x * f x) := by
  obtain ⟨C, hC⟩ := bound_on_compact hK hf hu
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  let T := Metric.cthickening 2 K
  have hT : IsCompact T := hK.cthickening
  have hb : Integrable (T.indicator (fun _ ↦ |D| * |C|)) μ :=
    (integrableOn_const hT.measure_lt_top.ne).integrable_indicator hT.measurableSet
  refine smearedLimit_of_dominated (fun k ↦
    ((measurable_snap_apply k w).mul (measurable_volumeLimit a ha k s)).aestronglyMeasurable)
    hb ?_ (.of_forall fun x ↦ ?_)
  · intro k
    refine .of_forall fun x ↦ ?_
    by_cases hx : w (squareSnap k ∘ x) = 0
    · rw [hx, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have hy := hwK hx
    have hxT : x ∈ T := Metric.mem_cthickening_of_dist_le _ _ _ _ hy (dist_snap_le k x)
    rw [Set.indicator_of_mem hxT, norm_mul, ← volume_snap a ha k s x]
    exact mul_le_mul ((hD _ hy).trans (le_abs_self _)) ((hC k _ hy).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have ht : Tendsto (fun k ↦ squareSnap k ∘ x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ squareSnap_tendsto (x i)
  by_cases hx : x ∈ K
  · exact ((hw.tendsto x).comp ht).mul (hu.tendsto_at hx)
  have hz : w x = 0 := by_contra fun hn ↦ hx (hwK hn)
  rw [hz, zero_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (hK.isClosed.isOpen_compl.mem_nhds hx)] with k hk
  have hk' : w (squareSnap k ∘ x) = 0 := by_contra fun hn ↦ hk (hwK hn)
  rw [hk', zero_mul]

/-- The distinct-cell term of the lattice moment. Only the values at pairwise
distinct snapped sites need an estimate. The discarded cells require separate control
to recover the full moment for tests whose support meets a diagonal. -/
theorem smeared_distinct_of_dominated
    (h : ∀ x, Function.Injective x →
      Tendsto (fun k ↦ volumeLimit (mesh a ha k) n s x) atTop (𝓝 (f x)))
    {w : (Fin n → ℂ) → ℂ} (hw : Continuous w) {b : (Fin n → ℂ) → ℝ} (hb : Integrable b)
    (hle : ∀ k, ∀ᵐ x, Function.Injective (squareSnap k ∘ x) →
      ‖w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x‖ ≤ b x) :
    SmearedLimit volume
      (fun k x ↦ {y | Function.Injective y}.indicator w (squareSnap k ∘ x) *
        volumeLimit (mesh a ha k) n s x) (fun x ↦ w x * f x) := by
  refine smeared_of_dominated h ae_injective_volume
    (fun k ↦ (measurable_snap_apply k _).aestronglyMeasurable) ?_ hb.norm ?_
  · filter_upwards [ae_injective_volume (n := n)] with x hx
    have ht : Tendsto (fun k ↦ squareSnap k ∘ x) atTop (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i ↦ squareSnap_tendsto (x i)
    refine ((hw.tendsto x).comp ht).congr' ?_
    filter_upwards [squareSnap_injective hx] with k hk
    exact (Set.indicator_of_mem hk w).symm
  intro k
  filter_upwards [hle k] with x hx
  by_cases hi : Function.Injective (squareSnap k ∘ x)
  · rw [Set.indicator_of_mem hi]
    exact (hx hi).trans (Real.le_norm_self _)
  rw [Set.indicator_of_notMem hi, zero_mul, norm_zero]
  exact norm_nonneg _

/-- Restore the repeated cells with a mesh-dependent nonnegative estimate whose
integral tends to zero. Only the distinct-cell part needs a fixed majorant. -/
theorem smeared_with_collisions
    (h : ∀ x, Function.Injective x →
      Tendsto (fun k ↦ volumeLimit (mesh a ha k) n s x) atTop (𝓝 (f x)))
    {w : (Fin n → ℂ) → ℂ} (hw : Continuous w) {b : (Fin n → ℂ) → ℝ} (hb : Integrable b)
    (hle : ∀ k, ∀ᵐ x, Function.Injective (squareSnap k ∘ x) →
      ‖w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x‖ ≤ b x)
    {r : ℕ → (Fin n → ℂ) → ℝ} (hr : ∀ k, Integrable (r k)) (hr₀ : ∀ k, ∀ᵐ x, 0 ≤ r k x)
    (hzero : Tendsto (fun k ↦ ∫ x, r k x) atTop (𝓝 0))
    (hcoll : ∀ k, ∀ᵐ x, ¬Function.Injective (squareSnap k ∘ x) →
      ‖w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x‖ ≤ r k x) :
    SmearedLimit volume (fun k x ↦ w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x)
      (fun x ↦ w x * f x) := by
  refine (smeared_distinct_of_dominated h hw hb hle).perturb (fun k ↦
    ((measurable_snap_apply k w).mul (measurable_volumeLimit a ha k s)).aestronglyMeasurable)
    hr hzero fun k ↦ ?_
  filter_upwards [hr₀ k, hcoll k] with x hx hc
  by_cases hi : Function.Injective (squareSnap k ∘ x)
  · rw [Set.indicator_of_mem hi, sub_self, norm_zero]
    exact hx
  rw [Set.indicator_of_notMem hi, zero_mul, zero_sub, norm_neg]
  exact hc hi

private theorem volume_cell (k : ℕ) (p : ℤ × ℤ) :
    volume {z | cell k z = p} = ENNReal.ofReal (1 / (k + 1 : ℝ)) ^ 2 := by
  let I (m : ℤ) := Set.Ico ((m : ℝ) / (k + 1 : ℝ)) (((m : ℝ) + 1) / (k + 1 : ℝ))
  have hp : 0 < (k + 1 : ℝ) := by positivity
  have hI (m : ℤ) (t : ℝ) : t ∈ I m ↔ ⌊(k + 1 : ℝ) * t⌋ = m := by
    rw [Int.floor_eq_iff, mul_comm _ t]
    exact and_congr (div_le_iff₀ hp) (lt_div_iff₀ hp)
  have hv (m : ℤ) : volume (I m) = ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    unfold I
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left]
  have he : {z | cell k z = p} = Complex.measurableEquivRealProd ⁻¹' (I p.1 ×ˢ I p.2) := by
    ext z
    simp only [Set.mem_ofPred_eq, cell, Prod.ext_iff, Set.mem_preimage, Set.mem_prod,
      Complex.measurableEquivRealProd_apply, hI]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, hv, hv, sq]

/-- The half-open cell blocks have the required mesh factor, also for repeated
lattice sites. Each marked point contributes its own copy of the cell area. -/
theorem volume_cells (k : ℕ) (p : Fin n → ℤ × ℤ) :
    volume.real {x | cell k ∘ x = p} = (1 / (k + 1 : ℝ)) ^ (2 * n) := by
  have he : {x | cell k ∘ x = p} = Set.univ.pi fun i ↦ {z | cell k z = p i} := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [measureReal_def, he, volume_pi_pi]
  simp only [volume_cell, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (k + 1 : ℝ)), pow_mul]

/-- Exact lattice series for the Lebesgue pairing at fixed mesh. Summability
follows from integrability of the snapped test times the infinite-volume kernel. -/
theorem hasSum_smeared (k : ℕ) {w : (Fin n → ℂ) → ℂ}
    (hw : Integrable (fun x ↦ w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x)) :
    HasSum (fun p : Fin n → ℤ × ℤ ↦ (1 / (k + 1 : ℝ)) ^ (2 * n) •
      (w (squarePoint k ∘ p) * volumeLimit (mesh a ha k) n s (squarePoint k ∘ p)))
      (∫ x, w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x) := by
  let S (p : Fin n → ℤ × ℤ) := {x | cell k ∘ x = p}
  have hm (p) : MeasurableSet (S p) :=
    (measurable_cells k) (measurableSet_singleton p)
  have hd : Pairwise (fun p q ↦ Disjoint (S p) (S q)) :=
    fun _ _ hpq ↦ Set.disjoint_left.mpr fun _ hp hq ↦ hpq (hp.symm.trans hq)
  have hu : (⋃ p, S p) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨cell k ∘ x, rfl⟩
  have hsum := hasSum_integral_iUnion hm hd hw.integrableOn
  rw [hu, setIntegral_univ] at hsum
  refine hsum.congr_fun fun p ↦ ?_
  rw [← volume_cells k p, ← setIntegral_const]
  refine setIntegral_congr_fun (hm p) fun x hx ↦ ?_
  have he : squareSnap k ∘ x = squarePoint k ∘ p := congrArg (squarePoint k ∘ ·) hx
  rw [← volume_snap a ha k s x, he]

/-- Convergence of a snapped pairing gives convergence of the corresponding
mesh-weighted lattice sums, with summability at every mesh. -/
theorem lattice_sums_of_smeared {w : (Fin n → ℂ) → ℂ}
    (h : SmearedLimit volume
      (fun k x ↦ w (squareSnap k ∘ x) * volumeLimit (mesh a ha k) n s x) f) :
    let term := fun (k : ℕ) (p : Fin n → ℤ × ℤ) ↦ (1 / (k + 1 : ℝ)) ^ (2 * n) •
      (w (squarePoint k ∘ p) * volumeLimit (mesh a ha k) n s (squarePoint k ∘ p))
    (∀ k, Summable (term k)) ∧
      Tendsto (fun k ↦ ∑' p, term k p) atTop (𝓝 (∫ x, f x)) := by
  have hs (k) := hasSum_smeared k (h.integrable_mesh k)
  exact ⟨fun k ↦ (hs k).summable, h.integral.congr' (.of_forall fun k ↦ (hs k).tsum_eq.symm)⟩

namespace ArmInput

variable (A : ArmInput)

/-- The unit-pair normalized lattice moments can be paired with any integrable
weight for a measure supported on a separated compact. -/
theorem normalized_smeared_on_compact (s : Fin n → Bool) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hsep : K ⊆ {x | Function.Injective x}) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {w : (Fin n → ℂ) → ℂ} (hw : Integrable w μ) :
    SmearedLimit μ (fun k x ↦ w x * volumeLimit (normalized k) n s x)
      (fun x ↦ w x * A.F n s x) :=
  smeared_on_compact hK ((A.continuous s).mono hsep)
    (A.normalized_uniform_on_compact s K hK hsep) hμ hw

/-- Integration against a finite measure concentrated on a separated compact. -/
theorem normalized_integral_on_compact [IsFiniteMeasure μ] (s : Fin n → Bool)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsep : K ⊆ {x | Function.Injective x})
    (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    SmearedLimit μ (fun k ↦ volumeLimit (normalized k) n s) (A.F n s) := by
  simpa only [one_mul] using
    A.normalized_smeared_on_compact s hK hsep hμ (integrable_const (1 : ℂ))

/-- All-space version with a test supported inside a separated compact, evaluated
at the lattice sites. This applies to Lebesgue measure on tuples. -/
theorem normalized_smeared_snap [IsLocallyFiniteMeasure μ] (s : Fin n → Bool)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsep : K ⊆ {x | Function.Injective x})
    {w : (Fin n → ℂ) → ℂ} (hw : Continuous w) (hwK : Function.support w ⊆ K) :
    SmearedLimit μ (fun k x ↦ w (squareSnap k ∘ x) * volumeLimit (normalized k) n s x)
      (fun x ↦ w x * A.F n s x) :=
  smeared_snap_on_compact hK ((A.continuous s).mono hsep)
    (A.normalized_uniform_on_compact s K hK hsep) hw hwK

/-- The unit-pair normalized moments as actual lattice sums against any continuous
test supported on a separated compact. No bound at the diagonals is required. -/
theorem normalized_lattice_sums (s : Fin n → Bool) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hsep : K ⊆ {x | Function.Injective x})
    {w : (Fin n → ℂ) → ℂ} (hw : Continuous w) (hwK : Function.support w ⊆ K) :
    let term := fun (k : ℕ) (p : Fin n → ℤ × ℤ) ↦ (1 / (k + 1 : ℝ)) ^ (2 * n) •
      (w (squarePoint k ∘ p) * volumeLimit (normalized k) n s (squarePoint k ∘ p))
    (∀ k, Summable (term k)) ∧
      Tendsto (fun k ↦ ∑' p, term k p) atTop (𝓝 (∫ x, w x * A.F n s x)) :=
  lattice_sums_of_smeared (A.normalized_smeared_snap s hK hsep hw hwK)

end ArmInput
end StatMech.ThreeState.SquareBox
