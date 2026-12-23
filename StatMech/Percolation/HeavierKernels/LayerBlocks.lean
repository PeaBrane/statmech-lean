module

public import StatMech.Percolation.CriticalDensity.Ceiling
public import StatMech.Percolation.HeavierKernels.Defs
public import StatMech.Percolation.HeavierKernels.LayerCriterion

/-!
# Percolation below a coupling with dense blocks

If one block has a large internal cluster with a fixed positive probability, then among many
independent blocks at least one has such a cluster, with probability close to `1`. In the union of
these blocks its density is smaller, but a kernel heavier than the inverse square has room for that.
A large cluster in one long block is still likely slightly below the given coupling.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open Peapods.LongRange (Config)
namespace StatMech.Excess

open ThresholdBlocks ThresholdLayers ThresholdRenorm Threshold LayerCriterion Interface

variable {J K : ℕ → ℝ≥0}

namespace LayerBlocks

/-- A dense block among the first `q` blocks of length `N` gives a cluster in their union. -/
theorem mem_denseEvent_of_good {N q i : ℕ} {η : ℝ} {ω : Config 1} (hi : i < q)
    (h : ω ∈ good N 1 η (i : ℤ)) : ω ∈ denseEvent (q * N) 1 (η / q) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hle : i * N + N ≤ q * N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N hi
  have hpull := pull_see (a := 0) (a' := (i : ℤ) * N) (b := i * N) (n := N) (N := q * N) hle
    (by push_cast; ring) ω
  obtain ⟨x, hx⟩ := h
  rw [filled_one_iff, ← hpull] at hx
  rw [denseEvent_one]
  refine ⟨shift (i * N) hle x, ?_⟩
  calc η / q * ((q * N : ℕ) : ℝ) = η * N := by push_cast; field_simp
    _ ≤ _ := hx
    _ ≤ _ := Nat.cast_le.mpr <| card_le_card_of_injOn (shift (i * N) hle)
        (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, linked_pull (mem_filter.mp hy).2⟩)
        (shift_injective _ _).injOn

/-- If a block of length `N` has a cluster with `η N` points with probability at least `η`, then a
block of length `q N` has a cluster of that size with probability at least `1 - (1 - η) ^ q`. -/
theorem one_sub_pow_le (K : ℕ → ℝ≥0) {N : ℕ} {η : ℝ} (q : ℕ)
    (h : η ≤ (lineLaw K).real {ω | ∃ x : Fin N, η * N ≤ (internalCluster N ω x).card}) :
    1 - (1 - η) ^ q ≤ (lineLaw K).real (denseEvent (q * N) 1 (η / q)) := by
  have hgood (i : ℤ) : η ≤ (lineLaw K).real (good N 1 η i) := by
    rw [lineLaw_good K i]
    refine h.trans_eq ?_
    rw [← denseEvent_one]
    rfl
  have hsub : (denseEvent (q * N) 1 (η / q))ᶜ ⊆ ⋂ i ∈ range q, (good N 1 η (i : ℤ))ᶜ :=
    fun ω hω ↦ Set.mem_iInter₂.mpr fun i hi hgi ↦
      hω (mem_denseEvent_of_good (mem_range.mp hi) hgi)
  have hind := (iIndepSet_iff_iIndep _ _).mp
    ((iIndepSet_good (L := N) (m := 1) (t := η) K).precomp Nat.cast_injective)
  have hprod := hind.meas_biInter (S := range q) (s := fun i : ℕ ↦ (good N 1 η (i : ℤ))ᶜ)
    fun i _ ↦ (MeasurableSpace.measurableSet_generateFrom rfl).compl
  have hreal : (lineLaw K).real (⋂ i ∈ range q, (good N 1 η (i : ℤ))ᶜ) ≤ (1 - η) ^ q := by
    rw [Measure.real_def, hprod, ENNReal.toReal_prod]
    refine (prod_le_prod₀ (g := fun _ ↦ 1 - η) (fun _ _ ↦ ENNReal.toReal_nonneg)
      fun i _ ↦ ?_).trans_eq (by rw [prod_const, card_range])
    rw [← Measure.real_def, probReal_compl_eq_one_sub (measurableSet_good _)]
    linarith [hgood i]
  have h1 := (measureReal_mono hsub (measure_ne_top (lineLaw K) _)).trans hreal
  rw [probReal_compl_eq_one_sub (measurableSet_denseEvent _ _ _)] at h1
  linarith

end LayerBlocks

open LayerBlocks

/-- **Percolation below `β`.** If `J` is summable, `d² J d → ∞` and `β J` has dense blocks, then
percolation occurs at some `β' < β`. -/
theorem exists_lt_theta_pos (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {β : ℝ} (hβ : 0 < β)
    (h : DenseBlocks (β.toNNReal • J)) :
    ∃ β' : ℝ, 0 ≤ β' ∧ β' < β ∧ 0 < (kernel J hJ).theta β' := by
  obtain ⟨η, hη, hN⟩ := h
  obtain ⟨pstar, D, h1, hcrit⟩ := theta_pos_of_large_cluster
  have hη1 : η ≤ 1 := by
    obtain ⟨N, hN⟩ := hN.exists
    exact hN.trans measureReal_le_one
  -- Enough blocks to have a large cluster in one of them.
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℕ, (1 - η) ^ q < 1 - pstar ∧ 0 < q := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - η) (by linarith) (by linarith)
    exact ((hlim.eventually_lt_const (sub_pos.mpr h1)).and (eventually_gt_atTop 0)).exists
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  set t := η / q with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_self hη.le hq1).trans hη1
  set b := max 2 (16 * D) / t ^ 2 with hb
  have hbt : b * t ^ 2 = max 2 (16 * D) := by
    rw [hb]
    field_simp
  have hb0 : 0 < b := div_pos (zero_lt_two.trans_le (le_max_left _ _)) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hheavy.eventually_ge_atTop (2 * b / β))
  -- A long block of length `q N`.
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * n₀ ≤ η * N ∧ 0 < N := by
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop _).and
      (eventually_gt_atTop 0)
  obtain ⟨N, hN, hNn, hN0⟩ := (hN.and_eventually hlarge).exists
  have hdense : pstar < (lineLaw (β.toNNReal • J)).real (denseEvent (q * N) 1 t) := by
    linarith [one_sub_pow_le (β.toNNReal • J) q hN]
  -- The cluster is still likely slightly below `β`.
  have hcont : Tendsto (fun r : ℝ ↦ (lineLaw (r.toNNReal • J)).real (denseEvent (q * N) 1 t))
      (𝓝[<] β) (𝓝 ((lineLaw (β.toNNReal • J)).real (denseEvent (q * N) 1 t))) :=
    (((continuous_denseEvent J _ _ _).comp continuous_real_toNNReal).tendsto β).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hrβ, hrlt⟩ := ((hcont.eventually_const_lt hdense).and
    (Ioo_mem_nhdsLT (show β / 2 < β by linarith))).exists
  have hr0 : 0 ≤ r := by linarith
  refine ⟨r, hr0, hrlt, ?_⟩
  have hpos := hcrit (r.toNNReal • J) (q * N) n₀ b t (by positivity) ht0.le ht1
    (hNn.trans_eq (by rw [ht]; push_cast; field_simp)) (hbt ▸ le_max_left _ _)
    (hbt ▸ le_max_right _ _)
    (fun d hd ↦ by
      have h2 := hn₀ d hd
      rw [div_le_iff₀ hβ] at h2
      have h3 : 0 ≤ (d : ℝ) ^ 2 * J d := by positivity
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal r hr0]
      nlinarith)
    (by rw [← denseEvent_one]; exact hr.le)
  rwa [theta_smul hJ, Real.coe_toNNReal r hr0] at hpos

end StatMech.Excess
