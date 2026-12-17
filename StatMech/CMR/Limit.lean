module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Tactic.Ring

/-!
# From finite blue-cluster signs to overlap moments in a selected limit

This is the limit-law step of Theorem 1 of *Blue-Cluster Density Imbalance Characterizes
Overlap Order in the Edwards–Anderson Spin Glass*. The exterior signs and strengthened
singleton estimates are inputs in the selected law, as is the spatial ergodic theorem for q.
We average for each fixed cluster shape before summing, so no cluster size moment is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace StatMech.CMR

variable {V Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

def spatialMean (q : V → Ω → ℝ) (B : Finset V) (ω : Ω) : ℝ :=
  (∑ y ∈ B, q y ω) / B.card

/-- Data in the limiting law. The intended σ-algebra is the translation-invariant one.
The events indexed by finite vertex sets are the possible finite root clusters. -/
structure Limit (V : Type*) (μ : Measure Ω) where
  root : V
  inv : MeasurableSpace Ω
  sub : inv ≤ mΩ
  q : V → Ω → ℝ
  meas : ∀ y, Measurable[mΩ] (q y)
  bound : ∀ y ω, |q y ω| ≤ 1
  box : ℕ → Finset V
  growing : Tendsto (fun n ↦ (box n).card) atTop atTop
  spatial : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ spatialMean q (box n) ω) atTop
    (𝓝 (μ[q root | inv] ω))
  cluster : Finset V → Set Ω
  event : ∀ A, MeasurableSet[mΩ] (cluster A)
  disjoint : Pairwise (Function.onFun Disjoint cluster)
  sign : ∀ A y, y ∉ A → ∫ ω in cluster A, q y ω * q root ω ∂μ ≤ 0

namespace Limit

variable (L : Limit V μ)

def Q := μ[L.q L.root | L.inv]

def finiteSites := ⋃ A, L.cluster A

def S := μ[L.finiteSites.indicator (L.q L.root) | L.inv]

def D := L.Q - L.S

omit mΩ in
private theorem mean_bound (q : V → Ω → ℝ) (hq : ∀ y ω, |q y ω| ≤ 1)
    (B : Finset V) (ω : Ω) : |spatialMean q B ω| ≤ 1 := by
  by_cases h : B.card = 0
  · simp [spatialMean, h]
  rw [spatialMean, abs_div, abs_of_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)), one_mul]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun y (_ : y ∈ B) ↦ hq y ω)).trans (by simp))

private theorem integrable_pair {f : Ω → ℝ} (hf : Integrable f μ) (y : V) :
    Integrable (fun ω ↦ L.q y ω * f ω) μ :=
  hf.bdd_mul (c := 1) (L.meas y).aestronglyMeasurable
    (.of_forall fun ω ↦ by simpa using L.bound y ω)

/-- A finite set of exceptional sites contributes zero in the spatial limit, even when
the test observable depends on the whole configuration. -/
theorem outside_nonpos (A : Finset V) {f : Ω → ℝ} (hf : Integrable f μ)
    (hs : ∀ y ∉ A, ∫ ω, L.q y ω * f ω ∂μ ≤ 0) : ∫ ω, L.Q ω * f ω ∂μ ≤ 0 := by
  classical
  let g := fun y ↦ ∫ ω, L.q y ω * f ω ∂μ
  have hsum (B : Finset V) : ∑ y ∈ B, g y ≤ ∑ y ∈ A, |g y| := by
    calc
      _ ≤ ∑ y ∈ B ∩ A, g y :=
        sum_le_sum_of_subset_of_nonpos inter_subset_left fun y hy hn ↦
          hs y (fun h ↦ hn (mem_inter.mpr ⟨hy, h⟩))
      _ ≤ ∑ y ∈ B ∩ A, |g y| := sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ abs_nonneg _
  have hlim : Tendsto (fun n ↦ ∫ ω, spatialMean L.q (L.box n) ω * f ω ∂μ) atTop
      (𝓝 (∫ ω, L.Q ω * f ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖) ?_ hf.norm ?_ ?_
    · intro n
      have hm : Measurable (spatialMean L.q (L.box n)) :=
        (measurable_fun_sum _ fun y _ ↦ L.meas y).div_const _
      exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · intro n
      refine .of_forall fun ω ↦ ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (mean_bound L.q L.bound _ _)
    · filter_upwards [L.spatial] with ω hω using hω.mul tendsto_const_nhds
  have hcard : Tendsto (fun n ↦ ((L.box n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp L.growing
  refine le_of_tendsto_of_tendsto' hlim
    ((tendsto_const_nhds (x := ∑ y ∈ A, |g y|)).div_atTop hcard) fun n ↦ ?_
  simp only [spatialMean, div_mul_eq_mul_div, sum_mul, integral_div,
    integral_finsetSum _ (fun y _ ↦ L.integrable_pair hf y)]
  exact div_le_div_of_nonneg_right (hsum _) (Nat.cast_nonneg _)

variable [IsProbabilityMeasure μ]

private theorem root_int : Integrable (L.q L.root) μ :=
  Integrable.of_bound (L.meas L.root).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by simpa using L.bound L.root ω)

omit [IsProbabilityMeasure μ] in
private theorem Q_bound : ∀ᵐ ω ∂μ, ‖L.Q ω‖ ≤ 1 := by
  simp only [Real.norm_eq_abs, Q]
  exact ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall (L.bound L.root))

omit [IsProbabilityMeasure μ] in
private theorem Q_mul {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ L.Q ω * f ω) μ :=
  hf.bdd_mul (show Integrable L.Q μ from integrable_condExp).aestronglyMeasurable L.Q_bound

private theorem project {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, L.Q ω * μ[f | L.inv] ω ∂μ = ∫ ω, L.Q ω * f ω ∂μ := by
  have h := condExp_stronglyMeasurable_mul_of_bound L.sub
    stronglyMeasurable_condExp hf 1 L.Q_bound
  exact (integral_congr_ae h.symm).trans (integral_condExp L.sub)

theorem root_moment :
    ∫ ω, L.Q ω * L.q L.root ω ∂μ = ∫ ω, L.Q ω ^ 2 ∂μ := by
  simpa only [sq, Q] using (L.project L.root_int).symm

omit [IsProbabilityMeasure μ] in
private theorem pair_on (f : Ω → ℝ) {T : Set Ω} (hT : MeasurableSet T) :
    ∫ ω, f ω * T.indicator (L.q L.root) ω ∂μ = ∫ ω in T, f ω * L.q L.root ω ∂μ := by
  simp_rw [← Set.indicator_mul_right, integral_indicator hT]

theorem shape_nonpos (A : Finset V) :
    ∫ ω in L.cluster A, L.Q ω * L.q L.root ω ∂μ ≤ 0 := by
  rw [← L.pair_on _ (L.event A)]
  refine L.outside_nonpos A (L.root_int.indicator (L.event A)) fun y hy ↦ ?_
  rw [L.pair_on _ (L.event A)]
  exact L.sign A y hy

/-- A strengthened singleton bound in the limit law, optionally on a disorder cutoff T. -/
def Singleton (T : Set Ω) (γ : ℝ) : Prop :=
  ∀ y, y ≠ L.root →
    ∫ ω in L.cluster {L.root}, L.q y ω * L.q L.root ω ∂μ ≤
      -(γ * ∫ ω in T, L.q y ω * L.q L.root ω ∂μ)

private theorem singleton_bound {T : Set Ω} {γ : ℝ} (hT : MeasurableSet T)
    (h : L.Singleton T γ) :
    ∫ ω in L.cluster {L.root}, L.Q ω * L.q L.root ω ∂μ ≤
      -(γ * ∫ ω in T, L.Q ω * L.q L.root ω ∂μ) := by
  let A := L.cluster {L.root}
  have hA : MeasurableSet A := L.event _
  let f := A.indicator (L.q L.root)
  let g := T.indicator (L.q L.root)
  have hf : Integrable f μ := L.root_int.indicator hA
  have hg : Integrable g μ := L.root_int.indicator hT
  have aux (r : Ω → ℝ) (hr : ∀ k : Ω → ℝ, Integrable k μ →
      Integrable (fun ω ↦ r ω * k ω) μ) :
      (∫ ω, r ω * (f ω + γ * g ω) ∂μ) =
        (∫ ω in A, r ω * L.q L.root ω ∂μ) + γ * ∫ ω in T, r ω * L.q L.root ω ∂μ := by
    simp only [mul_add, mul_left_comm _ γ, integral_add (hr f hf) ((hr g hg).const_mul γ),
      integral_const_mul]
    rw [← L.pair_on _ hA, ← L.pair_on _ hT]
  have haux := L.outside_nonpos {L.root} (hf.add (hg.const_mul γ))
  simp only [Pi.add_apply] at haux
  have add_neg (a b : ℝ) : a + b ≤ 0 ↔ a ≤ -b := by constructor <;> intro h <;> linarith
  rw [← add_neg, ← aux L.Q (fun _ hk ↦ L.Q_mul hk)]
  refine haux fun y hy ↦ ?_
  rw [aux _ (fun _ hk ↦ L.integrable_pair hk y), add_neg]
  exact h y (by simpa using hy)

variable [Countable V]

/-- Passing to the countable disjoint union of finite root-cluster shapes retains the
singleton improvement. This gives (10) for T = univ after projection. -/
theorem finite_bound {T : Set Ω} {γ : ℝ} (hT : MeasurableSet T) (h : L.Singleton T γ) :
    ∫ ω, L.Q ω * L.S ω ∂μ ≤ -(γ * ∫ ω in T, L.Q ω * L.q L.root ω ∂μ) := by
  classical
  have hF : MeasurableSet L.finiteSites := .iUnion L.event
  rw [S, L.project (L.root_int.indicator hF), L.pair_on _ hF]
  refine hasSum_le ?_
    (hasSum_integral_iUnion L.event L.disjoint (L.Q_mul L.root_int).integrableOn)
    (hasSum_ite_eq {L.root} _)
  intro A
  by_cases ha : A = {L.root}
  · simpa only [ha, ite_true] using L.singleton_bound hT h
  · simpa only [ite_eq_right ha] using L.shape_nonpos A

/-- The coefficient in the singleton inequality at a deterministic cutoff. -/
def gamma (M : ℝ) : ℝ := 2 / (Real.exp (2 * M) - 1)

theorem gamma_pos {M : ℝ} (hM : 0 < M) : 0 < gamma M :=
  div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

/-- Local estimates transferred to the selected law along continuity points of the
incident coupling sum. No integrability of the coupling sum is assumed. -/
structure Cutoffs : Prop where
  estimates : ∃ (h : Ω → ℝ) (M : ℕ → ℝ), Measurable h ∧ Tendsto M atTop atTop ∧
    ∀ n, 0 < M n ∧ L.Singleton {ω | h ω ≤ M n} (gamma (M n))

def q2 : ℝ := ∫ ω, L.Q ω ^ 2 ∂μ

def qs : ℝ := ∫ ω, L.Q ω * L.S ω ∂μ

def qd : ℝ := ∫ ω, L.Q ω * L.D ω ∂μ

def d2 : ℝ := ∫ ω, L.D ω ^ 2 ∂μ

/-- The cutoff disappears by dominated convergence against an integrable root test. -/
theorem strict_sign (h : L.Cutoffs) (hq : 0 < L.q2) : L.qs < 0 := by
  obtain ⟨g, M, hg, hM, hs⟩ := h.estimates
  let T := fun n ↦ {ω | g ω ≤ M n}
  have hm (n) : MeasurableSet (T n) := measurableSet_le hg measurable_const
  let f := fun ω ↦ L.Q ω * L.q L.root ω
  have hi : Integrable f μ := L.Q_mul L.root_int
  have ht : Tendsto (fun n ↦ ∫ ω in T n, f ω ∂μ) atTop (𝓝 L.q2) := by
    unfold q2
    rw [← L.root_moment]
    simp_rw [← integral_indicator (hm _)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun n ↦ (hi.indicator (hm n)).aestronglyMeasurable) hi.norm ?_ ?_
    · exact fun n ↦ .of_forall fun ω ↦ norm_indicator_le_norm_self _ _
    · refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hM.eventually (eventually_ge_atTop (g ω))] with n hn
      exact (Set.indicator_of_mem (show ω ∈ T n from hn) f).symm
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hq)).exists
  exact (L.finite_bound (hm n) (hs n).2).trans_lt
    (neg_lt_zero.mpr (mul_pos (gamma_pos (hs n).1) hn))

omit [Countable V] [IsProbabilityMeasure μ] in
theorem qd_eq : L.qd = L.q2 - L.qs := by
  unfold qd D q2 qs
  simp only [Pi.sub_apply, mul_sub, sq]
  exact integral_sub (L.Q_mul (show Integrable L.Q μ from integrable_condExp))
    (L.Q_mul (show Integrable L.S μ from integrable_condExp))

omit [Countable V] [IsProbabilityMeasure μ] in
private theorem D_sq_integrable : Integrable (fun ω ↦ L.D ω ^ 2) μ := by
  have hQ : Integrable L.Q μ := integrable_condExp
  have hD : Integrable L.D μ := hQ.sub (show Integrable L.S μ from integrable_condExp)
  have hb : ∀ᵐ ω ∂μ, ‖L.D ω‖ ≤ 2 := by
    have hf : ∀ ω, |L.finiteSites.indicator (L.q L.root) ω| ≤ 1 := by
      intro ω
      by_cases hw : ω ∈ L.finiteSites
      · simpa only [Set.indicator_of_mem hw] using L.bound L.root ω
      · simp [hw]
    have hS : ∀ᵐ ω ∂μ, |L.S ω| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hf)
    filter_upwards [L.Q_bound, hS] with ω hq hs
    exact (norm_sub_le _ _).trans (by rw [Real.norm_eq_abs (L.S ω)]; linarith)
  have hDD := hD.bdd_mul hD.aestronglyMeasurable hb
  simpa only [sq] using hDD

omit [Countable V] [IsProbabilityMeasure μ] in
private theorem moments (t : ℝ) : 2 * t * L.qd ≤ L.d2 + t ^ 2 * L.q2 := by
  have hQ : Integrable L.Q μ := integrable_condExp
  have hD : Integrable L.D μ := hQ.sub (show Integrable L.S μ from integrable_condExp)
  have hDD := L.D_sq_integrable
  simp only [sq] at hDD
  unfold qd d2 q2
  simp only [sq]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add hDD ((L.Q_mul hQ).const_mul _)]
  refine integral_mono ((L.Q_mul hD).const_mul _) (hDD.add ((L.Q_mul hQ).const_mul _)) ?_
  intro ω
  change 2 * t * (L.Q ω * L.D ω) ≤ L.D ω * L.D ω + t * t * (L.Q ω * L.Q ω)
  nlinarith [sq_nonneg (L.D ω - t * L.Q ω)]

/-- The strict direction and the intermediate ratio in Theorem 1. -/
theorem strict_moments (h : L.Cutoffs) (hq : 0 < L.q2) :
    L.qs < 0 ∧ L.qd ^ 2 / L.q2 ≤ L.d2 ∧ L.q2 < L.qd ^ 2 / L.q2 := by
  have hs := L.strict_sign h hq
  refine ⟨hs, ?_, ?_⟩
  · have ht := L.moments (L.qd / L.q2)
    field_simp at ht
    rw [div_le_iff₀ hq]
    nlinarith
  · rw [lt_div_iff₀ hq, L.qd_eq]
    nlinarith [mul_neg_of_pos_of_neg hq hs]

/-- The implication in the other direction is a separate input from the odd-channel
comparison. No positivity of either moment is presumed. -/
theorem order_iff (h : L.Cutoffs) (reverse : 0 < L.d2 → 0 < L.q2) :
    0 < L.q2 ↔ 0 < L.d2 := by
  refine ⟨fun hq ↦ ?_, reverse⟩
  obtain ⟨_, hle, hlt⟩ := L.strict_moments h hq
  exact (hq.trans hlt).trans_le hle

theorem inv_tanh_eq {M : ℝ} (hM : 0 < M) : (Real.tanh M)⁻¹ = 1 + gamma M := by
  have hp := Real.exp_pos M
  have he : 0 < Real.exp (2 * M) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [Real.tanh_eq, inv_div,
    ← mul_div_mul_right _ _ hp.ne', add_mul, sub_mul, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ← two_mul, gamma]
  field_simp
  ring

/-- The uniform singleton estimate at M = 2 d β b yields both bounds in (3).
The second bound includes zero overlap and needs no division by its second moment. -/
theorem bounded_moments {M : ℝ} (hM : 0 < M) (h : L.Singleton Set.univ (gamma M)) :
    (Real.tanh M)⁻¹ * L.q2 ≤ L.qd ∧ ((Real.tanh M)⁻¹) ^ 2 * L.q2 ≤ L.d2 := by
  have hs : L.qs ≤ -(gamma M * L.q2) := by
    simpa only [qs, q2, Measure.restrict_univ, L.root_moment] using L.finite_bound .univ h
  rw [inv_tanh_eq hM]
  have hd : (1 + gamma M) * L.q2 ≤ L.qd := by rw [L.qd_eq]; linarith
  have hp := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + gamma M from by
    linarith [gamma_pos hM])
  exact ⟨hd, by nlinarith [L.moments (1 + gamma M)]⟩

/-- Lattice coefficient for a cutoff covering the entire disorder law almost surely.
Here g is the sum of the incident edge strengths β |J|. -/
theorem bounded_lattice {d : ℕ} {β b : ℝ} (hd : 0 < d) (hβ : 0 < β) (hb : 0 < b)
    (g : Ω → ℝ) (hg : ∀ᵐ ω ∂μ, g ω ≤ 2 * d * β * b)
    (hs : L.Singleton {ω | g ω ≤ 2 * d * β * b} (gamma (2 * d * β * b))) :
    (Real.tanh (2 * d * β * b))⁻¹ * L.q2 ≤ L.qd ∧
      ((Real.tanh (2 * d * β * b))⁻¹) ^ 2 * L.q2 ≤ L.d2 := by
  refine L.bounded_moments (by positivity) fun y hy ↦ ?_
  have hu : {ω | g ω ≤ 2 * d * β * b} =ᵐ[μ] Set.univ := by
    filter_upwards [hg] with ω hω using iff_of_true hω (Set.mem_univ ω)
  rw [← setIntegral_congr_set hu]
  exact hs y hy

/-- Root event for the infinite-cluster sector of overlap sign s. -/
def sector (s : ℝ) : Set Ω := L.finiteSitesᶜ ∩ {ω | L.q L.root ω = s}

/-- Conditional density of an infinite-cluster sector, as in (1). -/
def density (s : ℝ) := μ[(L.sector s).indicator (fun _ ↦ (1 : ℝ)) | L.inv]

/-- For binary overlap, the signed infinite-cluster observable Q − S equals D₊ − D₋
almost surely, whether or not either sector has any infinite clusters. -/
theorem D_eq_density_sub (hb : ∀ ω, L.q L.root ω = 1 ∨ L.q L.root ω = -1) :
    L.D =ᵐ[μ] L.density 1 - L.density (-1) := by
  have hF : MeasurableSet L.finiteSites := .iUnion L.event
  let p := fun s ↦ (L.sector s).indicator (fun _ ↦ (1 : ℝ))
  have hp (s) : Integrable (p s) μ :=
    (integrable_const _).indicator (hF.compl.inter
      (measurableSet_eq_fun (L.meas L.root) measurable_const))
  have he : L.q L.root - L.finiteSites.indicator (L.q L.root) = p 1 - p (-1) := by
    funext ω
    by_cases hw : ω ∈ L.finiteSites <;> rcases hb ω with h | h <;>
      norm_num [p, sector, hw, h, Set.indicator]
  have h := condExp_sub L.root_int (L.root_int.indicator hF) L.inv
  rw [he] at h
  exact h.symm.trans (condExp_sub (hp 1) (hp (-1)) L.inv)

/-- The probability formulation of imbalance agrees with the second-moment formulation. -/
theorem imbalance_iff (hb : ∀ ω, L.q L.root ω = 1 ∨ L.q L.root ω = -1) :
    0 < L.d2 ↔ 0 < μ {ω | L.density 1 ω ≠ L.density (-1) ω} := by
  unfold d2
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg (L.D ω)) L.D_sq_integrable]
  have he : Function.support (fun ω ↦ L.D ω ^ 2) =ᵐ[μ]
      {ω | L.density 1 ω ≠ L.density (-1) ω} := by
    filter_upwards [L.D_eq_density_sub hb] with ω hω
    simp [Function.support, hω, sub_eq_zero]
  rw [measure_congr he]

/-- Theorem 1's equivalence conditional on the cited reverse theorem, with its hypothesis
expressed as positive probability of different infinite-cluster densities. -/
theorem order_iff_of_reverse (hb : ∀ ω, L.q L.root ω = 1 ∨ L.q L.root ω = -1)
    (h : L.Cutoffs) (reverse : 0 < μ {ω | L.density 1 ω ≠ L.density (-1) ω} → 0 < L.q2) :
    0 < L.q2 ↔ 0 < L.d2 :=
  L.order_iff h (reverse ∘ (L.imbalance_iff hb).mp)

/-- The deterministic cutoff follows from almost sure bounds for the 2d incident
couplings, without any independence assumption on them in the selected law. -/
theorem bounded_couplings {d : ℕ} {β b : ℝ} (hd : 0 < d) (hβ : 0 < β) (hb : 0 < b)
    {E : Type*} [Fintype E] (hcard : Fintype.card E = 2 * d)
    (J : E → Ω → ℝ) (hJ : ∀ e, ∀ᵐ ω ∂μ, |J e ω| ≤ b)
    (hs : L.Singleton {ω | (∑ e, β * |J e ω|) ≤ 2 * d * β * b} (gamma (2 * d * β * b))) :
    (Real.tanh (2 * d * β * b))⁻¹ * L.q2 ≤ L.qd ∧
      ((Real.tanh (2 * d * β * b))⁻¹) ^ 2 * L.q2 ≤ L.d2 := by
  refine L.bounded_lattice hd hβ hb (fun ω ↦ ∑ e, β * |J e ω|) ?_ hs
  filter_upwards [ae_all_iff.mpr hJ] with ω hω
  calc
    _ ≤ ∑ _ : E, β * b := sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hω e) hβ.le
    _ = _ := by simp [hcard, mul_assoc]

omit [Countable V] in
/-- If the local estimates are known at non-atomic levels, the required sequence of
continuity points exists even for a disorder law with atoms. -/
theorem cutoffs_of_nonatom (g : Ω → ℝ) (hg : Measurable g)
    (h : ∀ M : ℝ, 0 < M → μ {ω | g ω = M} = 0 →
      L.Singleton {ω | g ω ≤ M} (gamma M)) : L.Cutoffs := by
  have hd := (Measure.countable_meas_level_set_pos (μ := μ) hg).dense_compl ℝ
  have hM (n : ℕ) : ∃ M : ℝ, n < M ∧ μ {ω | g ω = M} = 0 := by
    obtain ⟨M, hm, hn⟩ := hd.exists_mem_open isOpen_Ioi
      (Set.nonempty_Ioi : (Set.Ioi (n : ℝ)).Nonempty)
    exact ⟨M, hn, nonpos_iff_eq_zero.mp (le_of_not_gt hm)⟩
  choose M hgt hz using hM
  have hp (n) := (Nat.cast_nonneg n).trans_lt (hgt n)
  exact ⟨g, M, hg, tendsto_atTop_mono (fun n ↦ (hgt n).le) tendsto_natCast_atTop_atTop,
    fun n ↦ ⟨hp n, h _ (hp n) (hz n)⟩⟩

/-- The probability residual in (9) counts sites in the finite root cluster only. -/
def finiteReach (y : V) := ⋃ A : {A : Finset V // y ∈ A}, L.cluster A.val

/-- Even with infinite mean finite-cluster size, the average of the probabilities
of reaching a site in the finite root cluster tends to zero. -/
theorem finite_residual :
    Tendsto (fun n ↦ (∑ y ∈ L.box n, μ.real (L.finiteReach y)) / (L.box n).card)
      atTop (𝓝 0) := by
  classical
  let r := fun y ↦ (L.finiteReach y).indicator (fun _ ↦ (1 : ℝ))
  have hm (y) : MeasurableSet (L.finiteReach y) := .iUnion fun A ↦ L.event A.val
  have hi (y) : Integrable (r y) μ := (integrable_const _).indicator (hm y)
  have h0 (y ω) : 0 ≤ r y ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hs (ω) : ∃ A : Finset V, ∀ y ∉ A, r y ω = 0 := by
    by_cases hw : ω ∈ L.finiteSites
    · obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hw
      refine ⟨A, fun y hy ↦ Set.indicator_of_notMem ?_ _⟩
      intro hr
      obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hr
      have hne : A ≠ B.val := fun e ↦ hy (e.symm ▸ B.prop)
      exact Set.disjoint_left.mp (L.disjoint hne) hA hB
    · refine ⟨∅, fun y _ ↦ Set.indicator_of_notMem ?_ _⟩
      intro hr
      obtain ⟨B, hB⟩ := Set.mem_iUnion.mp hr
      exact hw (Set.mem_iUnion.mpr ⟨B.val, hB⟩)
  have ht (ω) : Tendsto (fun n ↦ spatialMean r (L.box n) ω) atTop (𝓝 0) := by
    obtain ⟨A, hA⟩ := hs ω
    have hc : Tendsto (fun n ↦ ((L.box n).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp L.growing
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := ∑ y ∈ A, r y ω)).div_atTop hc) ?_ ?_
    · exact fun n ↦ div_nonneg (sum_nonneg (fun _ _ ↦ h0 _ _)) (Nat.cast_nonneg _)
    intro n
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ y ∈ L.box n ∩ A, r y ω :=
        sum_le_sum_of_subset_of_nonpos inter_subset_left fun y hy hn ↦
          (hA y fun h ↦ hn (mem_inter.mpr ⟨hy, h⟩)).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ h0 _ _
  have hlim : Tendsto (fun n ↦ ∫ ω, spatialMean r (L.box n) ω ∂μ) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const _) ?_ (.of_forall ht)
    · intro n
      exact ((measurable_fun_sum _ fun y _ ↦ measurable_const.indicator
        (hm y)).div_const _).aestronglyMeasurable
    · intro n
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      refine mean_bound r ?_ _ _
      intro y x
      rw [← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self (fun _ : Ω ↦ (1 : ℝ)) x).trans (by simp)
  simpa only [spatialMean, integral_div, integral_finsetSum _ (fun y _ ↦ hi y),
    r, integral_indicator_const _ (hm _), smul_eq_mul, mul_one, integral_zero] using hlim

end Limit
end StatMech.CMR
