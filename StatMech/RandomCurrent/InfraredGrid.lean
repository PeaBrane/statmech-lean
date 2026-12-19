module

public import StatMech.RandomCurrent.Infrared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence of the finite Green sums in ADS (3.14)–(3.15). Even tori have side
length `2n`. Each momentum cell is sampled at its lower corner. The omitted zero mode
is represented by the zero reciprocal at the origin. -/
@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open scoped Real RealInnerProductSpace
namespace StatMech.RandomCurrent.NearestNeighbor

variable {d n : ℕ}

/-- Integer frequencies in a half-open fundamental domain. -/
def frequencies (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Ico (-(n : ℤ)) (n : ℤ)

def mode (n : ℕ) (k : Fin d → ℤ) : Momentum d :=
  WithLp.toLp 2 fun i => (k i : ℝ) / (2 * n)

def index (n : ℕ) (p : Momentum d) : Fin d → ℤ :=
  fun i => ⌊p i * (2 * n)⌋

def sample (n : ℕ) (p : Momentum d) := mode n (index n p)

private theorem index_mem_iff (hn : 0 < n) (p : Momentum d) :
    index n p ∈ frequencies d n ↔ p ∈ zone d := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold frequencies zone index
  rw [Fintype.mem_piFinset, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [mem_Ico, Int.le_floor, Int.floor_lt, Int.cast_neg, Int.cast_natCast, Set.mem_Ico]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * (n : ℝ))
      linarith
    · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2 * (n : ℝ))
      linarith
  · rintro ⟨hl, hr⟩
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl hn'.le]
    · linarith [mul_lt_mul_of_pos_right hr hn']

theorem mode_mem (hn : 0 < n) {k : Fin d → ℤ} (hk : k ∈ frequencies d n) :
    mode n k ∈ zone d := by
  intro i
  obtain ⟨hl, hr⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hk i)
  change (k i : ℝ) / (2 * n) ∈ Set.Ico _ _
  rw [Set.mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have hl' : -(n : ℝ) ≤ k i := by exact_mod_cast hl
  have hr' : (k i : ℝ) < n := by exact_mod_cast hr
  constructor <;> linarith

private def interval (n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 * n)) ((j + 1 : ℝ) / (2 * n))

private def cell (n : ℕ) (k : Fin d → ℤ) : Set (Momentum d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
    Set.univ.pi (fun i => interval n (k i))

private theorem mem_cell_iff (hn : 0 < n) (p : Momentum d) (k : Fin d → ℤ) :
    p ∈ cell n k ↔ index n p = k := by
  rw [cell, Set.mem_preimage, Set.mem_univ_pi, funext_iff]
  refine forall_congr' fun i => ?_
  change p i ∈ Set.Ico _ _ ↔ ⌊p i * (2 * n)⌋ = k i
  rw [Set.mem_Ico, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), Int.floor_eq_iff]

private theorem measurableSet_cell (n : ℕ) (k : Fin d → ℤ) : MeasurableSet (cell n k) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

private theorem volume_cell (n : ℕ) (k : Fin d → ℤ) :
    volume (cell n k) = ENNReal.ofReal ((2 * (n : ℝ))⁻¹) ^ d := by
  have hm : MeasurableSet (Set.univ.pi fun i => interval n (k i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [cell, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).measure_preimage
    hm.nullMeasurableSet, volume_pi_pi]
  simp [interval, Real.volume_Ico, add_div, one_div]

private theorem quadrature (hn : 0 < n) (f : Momentum d → ℝ) :
    (zone d).indicator (fun p => f (sample n p)) =
      fun p => ∑ k ∈ frequencies d n, (cell n k).indicator (fun _ => f (mode n k)) p := by
  funext p
  by_cases hp : p ∈ zone d
  · rw [Set.indicator_of_mem hp, sum_eq_single_of_mem (index n p) ((index_mem_iff hn p).mpr hp)]
    · rw [Set.indicator_of_mem ((mem_cell_iff hn p (index n p)).mpr rfl)]
      rfl
    · intro k _ hk
      exact Set.indicator_of_notMem ((mem_cell_iff hn p k).not.mpr (Ne.symm hk)) _
  · rw [Set.indicator_of_notMem hp]
    symm
    refine sum_eq_zero fun k hk => Set.indicator_of_notMem ?_ _
    intro hc
    exact hp ((index_mem_iff hn p).mp ((mem_cell_iff hn p k).mp hc ▸ hk))

private theorem cell_integrable (n : ℕ) (k : Fin d → ℤ) (v : ℝ) :
    Integrable ((cell n k).indicator (fun _ => v)) := by
  apply (integrable_indicator_iff (measurableSet_cell n k)).mpr
  exact integrableOn_const (by rw [volume_cell]; finiteness)

theorem integral_sample (hn : 0 < n) (f : Momentum d → ℝ) :
    (∫ p in zone d, f (sample n p)) =
      ((2 * (n : ℝ))⁻¹)^d * ∑ k ∈ frequencies d n, f (mode n k) := by
  rw [← integral_indicator (measurableSet_zone d), quadrature hn f,
    integral_finsetSum _ (fun k _ => cell_integrable n k (f (mode n k))), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell _ _), Measure.real, volume_cell,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private theorem sample_error (hn : 0 < n) (p : Momentum d) (i : Fin d) :
    dist (sample n p i) (p i) ≤ (2 * (n : ℝ))⁻¹ := by
  let L := 2 * (n : ℝ)
  have hL : 0 < L := by unfold L; positivity
  change dist ((⌊p i * L⌋ : ℝ) / L) (p i) ≤ L⁻¹
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hL).mpr (Int.floor_le _))),
    neg_sub, sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hL, add_comm]
  exact (Int.lt_floor_add_one _).le

theorem sample_tendsto (p : Momentum d) : Tendsto (fun n => sample n p) atTop (𝓝 p) := by
  have h : Tendsto (fun n => (sample n p).ofLp) atTop (𝓝 p.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_gt_atTop 0).mono fun n hn => sample_error hn p i)
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two))
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp h

private theorem mode_gap (hn : 0 < n) (k : Fin d → ℤ) (hk : mode n k ≠ 0) :
    (2 * (n : ℝ))⁻¹ ≤ ‖mode n k‖ := by
  have hex : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (PiLp.ext fun i => by simp [mode, h i])
  obtain ⟨i, hi⟩ := hex
  apply le_trans _ (PiLp.norm_apply_le (mode n k) i)
  change (2 * (n : ℝ))⁻¹ ≤ ‖(k i : ℝ) / (2 * n)‖
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ)), ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hi) (by positivity)

private theorem sample_distortion (hn : 0 < n) (p : Momentum d) (hq : sample n p ≠ 0) :
    ‖p‖ ^ 2 ≤ (4 * d) * ‖sample n p‖ ^ 2 := by
  have herr := mode_gap hn (index n p) hq
  rw [EuclideanSpace.real_norm_sq_eq p]
  calc
    _ ≤ ∑ _i : Fin d, (2 * ‖sample n p‖)^2 := by
      refine sum_le_sum fun i _ => sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ‖sample n p‖), ← Real.norm_eq_abs]
      have h1 := (sample_error hn p i).trans herr
      have h2 := PiLp.norm_apply_le (sample n p) i
      rw [dist_comm] at h1
      rw [← dist_zero_right]
      exact (dist_triangle (p i) (sample n p i) 0).trans
        (by rw [two_mul, dist_zero_right]; exact add_le_add h1 h2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]; ring

private theorem sample_zero (n : ℕ) : sample n (0 : Momentum d) = 0 := by
  exact PiLp.ext fun i => by simp [sample, mode, index]

private def kernel (x : Fin d → ℤ) (p : Momentum d) : ℝ :=
  Real.cos (2 * π * ⟪p, embed x⟫) * (energy p)⁻¹

private theorem kernel_zero (x : Fin d → ℤ) : kernel x 0 = 0 := by
  simp [kernel, energy]

private theorem kernel_tendsto (x : Fin d → ℤ) {p : Momentum d} (hp : p ∈ zone d) :
    Tendsto (fun n => kernel x (sample n p)) atTop (𝓝 (kernel x p)) := by
  by_cases hz : p = 0
  · simp [hz, sample_zero]
  have he : energy p ≠ 0 := ne_of_gt <| lt_of_lt_of_le (by positivity) (energy_lower hp)
  have h : ContinuousAt (kernel x) p := by
    unfold kernel
    exact ContinuousAt.mul (by fun_prop) (continuous_energy.continuousAt.inv₀ he)
  exact h.tendsto.comp (sample_tendsto p)

private theorem kernel_bound (x : Fin d → ℤ) (hn : 0 < n) {p : Momentum d} (hp : p ∈ zone d) :
    ‖kernel x (sample n p)‖ ≤ (4 * d) * ‖p‖ ^ (-(2 : ℝ)) := by
  by_cases hq : sample n p = 0
  · rw [hq, kernel_zero, norm_zero]
    positivity
  have hqz : sample n p ∈ zone d := mode_mem hn ((index_mem_iff hn p).mpr hp)
  have hp0 : p ≠ 0 := by
    intro h
    exact hq (h ▸ sample_zero n)
  have h := sample_distortion hn p hq
  calc
    _ ≤ ‖density (sample n p)‖ := by
      rw [density, Set.indicator_of_mem hqz, kernel, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
    _ ≤ ‖sample n p‖ ^ (-(2 : ℝ)) := density_bound _
    _ ≤ _ := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two,
        Real.rpow_neg (norm_nonneg _), Real.rpow_two, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact h

/-- The normalized real Green sum on the torus of side `2n`. -/
def greenSum (n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ((2 * (n : ℝ))⁻¹)^d * ∑ k ∈ frequencies d n,
    Real.cos (2 * π * ⟪mode n k, embed x⟫) * (energy (mode n k))⁻¹

/-- ADS (3.15) for nearest neighbors. The domination at the singularity uses the
frequency gap on every grid and the inverse-square majorant on the whole zone. -/
theorem greenSum_tendsto (hd : 3 ≤ d) (x : Fin d → ℤ) :
    Tendsto (fun n => greenSum n x) atTop (𝓝 (green x)) := by
  have hgreen : green x = ∫ p in zone d, kernel x p := by
    rw [← integral_indicator (measurableSet_zone d)]
    unfold green
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ zone d <;> simp [kernel, density, hp]
  rw [hgreen]
  have ht : Tendsto (fun n => ∫ p in zone d, kernel x (sample n p)) atTop
      (𝓝 (∫ p in zone d, kernel x p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : Momentum d => (4 * d) * ‖p‖ ^ (-(2 : ℝ))) ?_ ?_
      ((integrable_zone_inverse_square hd).const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply Integrable.aestronglyMeasurable
      apply (integrable_indicator_iff (measurableSet_zone d)).mp
      rw [quadrature hn (kernel x)]
      exact integrable_finsetSum _ fun k _ => cell_integrable n k _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (ae_restrict_mem (measurableSet_zone d)).mono fun p hp => kernel_bound x hn hp
    · exact (ae_restrict_mem (measurableSet_zone d)).mono fun p hp => kernel_tendsto x hp
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_sample hn (kernel x)

private theorem embed_sub (x y : Fin d → ℤ) : embed (x - y) = embed x - embed y := by
  exact PiLp.ext fun i => by simp [embed]

private theorem cosine_sum_nonneg (p : Momentum d) (B : Finset (Fin d → ℤ)) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, Real.cos (2 * π * ⟪p, embed (x - y)⟫) := by
  let θ (x : Fin d → ℤ) := 2 * π * ⟪p, embed x⟫
  have heq (x y : Fin d → ℤ) : Real.cos (2 * π * ⟪p, embed (x - y)⟫) =
      Real.cos (θ x) * Real.cos (θ y) + Real.sin (θ x) * Real.sin (θ y) := by
    rw [embed_sub, inner_sub_right, mul_sub, Real.cos_sub]
  simp only [heq, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Fourier inversion and the nonzero-mode bound (1.16) imply (3.13) for the
indicator of any finite block. The coefficient at zero is split off as `z`, the
normalized zero mode, so the remaining spectrum `F` has `F 0 = 0`. -/
theorem block_gaussian_domination (n : ℕ) (β z : ℝ)
    {T : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {F : (Fin d → ℤ) → ℝ} (hzero : F 0 = 0)
    (hinv : ∀ x y, T x y = z + ((2 * (n : ℝ))⁻¹)^d *
      ∑ k ∈ frequencies d n, Real.cos (2 * π * ⟪mode n k, embed (x - y)⟫) * F k)
    (hF : ∀ k ∈ frequencies d n, k ≠ 0 → F k ≤ (1 / (2 * β)) * (energy (mode n k))⁻¹)
    (B : Finset (Fin d → ℤ)) :
    ∑ x ∈ B, ∑ y ∈ B, T x y ≤
        (1 / (2 * β)) * (∑ x ∈ B, ∑ y ∈ B, greenSum n (x - y)) + z * (B.card : ℝ)^2 := by
  let A := ((2 * (n : ℝ))⁻¹)^d
  let W (k : Fin d → ℤ) := ∑ x ∈ B, ∑ y ∈ B, Real.cos (2 * π * ⟪mode n k, embed (x - y)⟫)
  have hsum (f : (Fin d → ℤ) → ℝ) :
      (∑ x ∈ B, ∑ y ∈ B, A * ∑ k ∈ frequencies d n,
        Real.cos (2 * π * ⟪mode n k, embed (x - y)⟫) * f k) =
      A * ∑ k ∈ frequencies d n, W k * f k := by
    simp only [W, ← mul_sum, sum_mul]
    congr 1
    rw [sum_comm (s := frequencies d n)]
    exact sum_congr rfl fun _ _ => sum_comm
  have hle : ∑ k ∈ frequencies d n, W k * F k ≤
      (1 / (2 * β)) * ∑ k ∈ frequencies d n, W k * (energy (mode n k))⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mul_left_comm (1 / (2 * β))]
    apply mul_le_mul_of_nonneg_left _ (cosine_sum_nonneg (mode n k) B)
    by_cases h : k = 0
    · subst k
      have h0 : mode n (0 : Fin d → ℤ) = 0 := PiLp.ext fun i => by simp [mode]
      simp [hzero, h0, energy]
    exact hF k hk h
  simp only [hinv, sum_add_distrib, greenSum]
  rw [hsum F, hsum (fun k => (energy (mode n k))⁻¹), sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, add_comm, mul_left_comm (1 / (2 * β))]
  refine add_le_add (mul_le_mul_of_nonneg_left hle (by unfold A; positivity)) ?_
  exact le_of_eq (by ring)

section ZeroMode

variable {V Ω : Type*}

/-- On a periodic spin system the spatial mean is the projection onto the constant
mode. Subtracting it from a finite block sum gives a nonnegative mean square, so
the global mode is bounded by every block's mean correlation. -/
theorem zero_mode_le_block [Fintype Ω] (p : Ω → ℝ) (σ : Ω → V → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {T : V → V → ℝ} (hT : ∀ x y, T x y = ∑ ω, p ω * (σ ω x * σ ω y))
    {F B : Finset V} (hF : F.Nonempty) (hB : B ⊆ F) {z : ℝ}
    (hrow : ∀ x ∈ F, ∑ y ∈ F, T x y = F.card * z) :
    0 ≤ z ∧ z * (B.card : ℝ)^2 ≤ ∑ x ∈ B, ∑ y ∈ B, T x y := by
  let M (A : Finset V) (ω : Ω) := ∑ x ∈ A, σ ω x
  have hprod (A D : Finset V) :
      ∑ ω, p ω * (M A ω * M D ω) = ∑ x ∈ A, ∑ y ∈ D, T x y := by
    simp only [M, sum_mul_sum, hT]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have hcross (A : Finset V) (hA : A ⊆ F) :
      ∑ ω, p ω * (M A ω * M F ω) = A.card * (F.card * z) := by
    rw [hprod, sum_congr rfl (fun x hx => hrow x (hA hx)), sum_const, nsmul_eq_mul]
  have hf : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hF
  have hf2 := hcross F Subset.rfl
  constructor
  · have hz : 0 ≤ ∑ ω, p ω * (M F ω * M F ω) :=
      sum_nonneg fun ω _ => mul_nonneg (hp ω) (mul_self_nonneg _)
    rw [hf2] at hz
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hz hf) hf
  · have h : 0 ≤ ∑ ω, p ω * (F.card * M B ω - B.card * M F ω) ^ 2 :=
      sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
    have heq : ∀ ω, p ω * (F.card * M B ω - B.card * M F ω) ^ 2 =
        (F.card : ℝ)^2 * (p ω * (M B ω * M B ω)) -
        2 * F.card * B.card * (p ω * (M B ω * M F ω)) +
        (B.card : ℝ)^2 * (p ω * (M F ω * M F ω)) := fun ω => by ring
    simp_rw [heq] at h
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      hcross B hB, hf2, hprod] at h
    apply le_of_mul_le_mul_left _ (pow_pos hf 2)
    linarith

/-- ADS (3.17) from finite susceptibility and fixed-pair comparison with the plus
state. This avoids passing a limit through a sum over a growing volume. The block
bound is supplied by `zero_mode_le_block` once the block fits in the torus. -/
theorem zero_mode_of_susceptibility [AddGroup V] [Infinite V]
    {T P : ℕ → V → V → ℝ} {z : ℕ → ℝ} {g : V → ℝ} (hs : Summable g)
    (hlim : ∀ x y, Tendsto (fun n => P n x y) atTop (𝓝 (g (x - y))))
    (hcomp : ∀ x y, ∀ᶠ n in atTop, T n x y ≤ P n x y)
    (hblock : ∀ B : Finset V, ∀ᶠ n in atTop,
      0 ≤ z n ∧ z n * (B.card : ℝ)^2 ≤ ∑ x ∈ B, ∑ y ∈ B, T n x y) :
    Tendsto z atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B, _, hsum⟩ := vanishing_of_displacement_decay hs.tendsto_cofinite_zero ε hε
  have hpair : ∀ᶠ n in atTop, ∀ x ∈ B, ∀ y ∈ B, T n x y ≤ P n x y :=
    (eventually_all_finset B).mpr fun x _ =>
      (eventually_all_finset B).mpr fun y _ => hcomp x y
  filter_upwards [hblock B, hpair,
    (tendsto_pair_sum B hlim).eventually (gt_mem_nhds hsum)] with n hn hpair hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.1]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (B.card : ℝ))
  exact hn.2.trans_lt <| lt_of_le_of_lt
    (sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x hx y hy) hlt

end ZeroMode

/-- Combine (3.13)–(3.19) on `ℤ^d`. The inputs remaining here are finite-volume
Gaussian domination, comparison of periodic and free boundary conditions, vanishing
of the subcritical zero mode, and thermodynamic limits of the free two-point function. -/
theorem vanishing_of_gaussian_domination (hd : 3 ≤ d) {βc : ℝ} (hβc : 0 < βc)
    {free torus : ℝ → ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {bulk : ℝ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {C : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {zeroMode : ℝ → ℕ → ℝ}
    (hdom : ∀ β ∈ Set.Ioo 0 βc, ∀ B : Finset (Fin d → ℤ), ∀ᶠ n in atTop,
      ∑ x ∈ B, ∑ y ∈ B, torus β n x y ≤
        (1 / (2 * β)) * (∑ x ∈ B, ∑ y ∈ B, greenSum n (x - y)) +
          zeroMode β n * (B.card : ℝ)^2)
    (hcomp : ∀ β ∈ Set.Ioo 0 βc, ∀ x y, ∀ᶠ n in atTop, free β n x y ≤ torus β n x y)
    (hz : ∀ β ∈ Set.Ioo 0 βc, Tendsto (zeroMode β) atTop (𝓝 0))
    (hfree : ∀ β ∈ Set.Ioo 0 βc, ∀ x y, Tendsto (fun n => free β n x y) atTop (𝓝 (bulk β x y)))
    (hc : ∀ x y, Tendsto (fun β => bulk β x y) (𝓝[<] βc) (𝓝 (C x y))) :
    Vanishing C := by
  refine vanishing_of_green_domination (a := 1 / (2 * βc)) (by positivity) ?_
    (vanishing_green hd)
  exact averaged_ir_of_zero_mode (green := fun n x y => greenSum n (x - y))
    hβc hdom hcomp (fun x y => greenSum_tendsto hd (x - y)) hz hfree hc

end StatMech.RandomCurrent.NearestNeighbor
