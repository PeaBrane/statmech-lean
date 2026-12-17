module

public import StatMech.CMR.Limit
public import StatMech.CMR.Cluster
public import StatMech.CMR.Root
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Transferring finite CMR inequalities to a selected law

A volume samples real disorder on finitely many edges. For a fixed cluster shape or a marked
site it supplies a finite spin model with that disorder. The required local convergence is
stated only for the corresponding observables. Neither the signs nor the singleton inequalities
are assumptions. The torus construction, convergence and spatial ergodic theorem are external.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology

namespace StatMech.CMR

/-- Finite data for a root cluster shape and a marked exterior spin. -/
structure ClusterSample where
  vertices : ℕ
  internalEdges : ℕ
  cutEdges : ℕ
  states : ℕ
  region : Region (Fin vertices) (Fin internalEdges) (Fin cutEdges) (Fin states)
  mark : Fin states → Bool
  internal : ∀ r, 0 ≤ region.h r
  crossing : ∀ e, 0 ≤ region.k e
  nonneg : ∀ σ, 0 ≤ region.w σ
  positive : ∃ σ, 0 < region.w σ

def ClusterSample.overlap (C : ClusterSample) := C.region.overlap C.mark

/-- Finite data after deleting just the root. The two replica sums below use the same
realization of this exterior model and the same incident edge signs. -/
structure StarSample where
  edges : ℕ
  states : ℕ
  k : Fin edges → ℝ
  nonneg : ∀ e, 0 ≤ k e
  sign : Fin edges → Bool
  exterior : Weight (Fin states)
  endpoint : Fin edges → Fin states → Bool
  mark : Fin states → Bool

namespace StarSample

variable (S : StarSample)

def strength := ∑ e, S.k e

def singleton := singletonOverlap S.k S.sign S.exterior.mass S.endpoint S.mark

def correlation := rootCorrelation S.k S.sign S.exterior.mass S.endpoint S.mark

/-- The unconditioned two-replica overlap correlation at fixed disorder. -/
def pair : ℝ :=
  (∑ b : Bool, ∑ σ, ∑ c : Bool, ∑ τ,
    rootWeight S.k S.sign S.exterior.mass S.endpoint b σ *
      rootWeight S.k S.sign S.exterior.mass S.endpoint c τ *
      (spin (b ^^ c) * spin (S.mark σ ^^ S.mark τ))) /
    rootPartition S.k S.sign S.exterior.mass S.endpoint ^ 2

/-- Replica independence is used here in finite volume only. -/
theorem pair_eq_sq : S.pair = S.correlation ^ 2 := by
  unfold pair correlation rootCorrelation rootCorrelationNum
  rw [div_pow, sq (∑ _, _)]
  congr 1
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun σ _ ↦ sum_congr rfl fun c _ ↦
    sum_congr rfl fun τ _ ↦ ?_
  rw [← show Tilt.sign = spin from rfl, Tilt.sign_xor, Tilt.sign_xor]
  ring

/-- The cutoff is on the disorder alone. -/
def truncated (M : ℝ) := if S.strength ≤ M then S.pair else 0

theorem cutoff_estimate (M : ℝ) :
    S.singleton ≤ -(Limit.gamma M * S.truncated M) := by
  have hn : 0 ≤ S.strength := sum_nonneg fun e _ ↦ S.nonneg e
  rcases hn.eq_or_lt with hz | hp
  · obtain ⟨h1, h2⟩ := lemma3_zero S.k S.sign S.exterior.mass S.endpoint S.mark S.nonneg hz.symm
    simp [truncated, pair_eq_sq, correlation, singleton, h1, h2]
  have hs : Limit.gamma S.strength * S.correlation ^ 2 ≤ -S.singleton :=
    lemma3 S.k S.sign S.exterior.mass S.endpoint S.mark S.nonneg hp
  rw [le_neg]
  unfold truncated
  split
  next h =>
    rw [pair_eq_sq]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hs
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    · gcongr
  next =>
    rw [mul_zero]
    exact (mul_nonneg (Limit.gamma_pos hp).le (sq_nonneg _)).trans hs

end StarSample

/-- Arbitrary disorder law on a finite family of real couplings, together with the
corresponding finite model. The number of edges can vary along a sequence of volumes. -/
structure Volume (A : Type) where
  edges : ℕ
  disorder : ProbabilityMeasure (Fin edges → ℝ)
  sample : (Fin edges → ℝ) → A

namespace Volume

def average {A : Type} (v : Volume A) (f : A → ℝ) : ℝ :=
  ∫ J, f (v.sample J) ∂v.disorder

def integrable {A : Type} (v : Volume A) (f : A → ℝ) : Prop :=
  Integrable (fun J ↦ f (v.sample J)) v.disorder

theorem exterior_nonpos (v : Volume ClusterSample) : v.average ClusterSample.overlap ≤ 0 :=
  integral_nonpos fun J ↦ (v.sample J).region.lemma2_nonpos (v.sample J).mark
    (v.sample J).internal (v.sample J).crossing

theorem singleton_le (v : Volume StarSample) (M : ℝ)
    (hi : v.integrable StarSample.singleton)
    (ht : v.integrable (fun S ↦ S.truncated M)) :
    v.average StarSample.singleton ≤
      -(Limit.gamma M * v.average (fun S ↦ S.truncated M)) := by
  unfold average
  rw [← integral_const_mul, ← integral_neg]
  exact integral_mono hi ((Integrable.const_mul ht _).neg) fun J ↦
    (v.sample J).cutoff_estimate M

end Volume

variable {V Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Local convergence data for a selected law. A finite model may depend on the marked
vertices. For a fixed exterior site, all cutoffs use the same sequence of star experiments.
The disorder variable g is the limiting sum of incident strengths. -/
structure Selection (V : Type*) (μ : Measure Ω) where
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
  g : Ω → ℝ
  measurable_g : Measurable[mΩ] g
  regions : ∀ A y, y ∉ A → ∃ v : ℕ → Volume ClusterSample,
    (∀ n, (v n).integrable ClusterSample.overlap) ∧
    Tendsto (fun n ↦ (v n).average ClusterSample.overlap) atTop
      (𝓝 (∫ ω in cluster A, q y ω * q root ω ∂μ))
  stars : ∀ y, y ≠ root → ∃ v : ℕ → Volume StarSample,
    (∀ n, (v n).integrable StarSample.singleton) ∧
    Tendsto (fun n ↦ (v n).average StarSample.singleton) atTop
      (𝓝 (∫ ω in cluster {root}, q y ω * q root ω ∂μ)) ∧
    ∀ M : ℝ, 0 < M → μ {ω | g ω = M} = 0 →
      (∀ n, (v n).integrable (fun S ↦ S.truncated M)) ∧
      Tendsto (fun n ↦ (v n).average (fun S ↦ S.truncated M)) atTop
        (𝓝 (∫ ω in {ω | g ω ≤ M}, q y ω * q root ω ∂μ))

namespace Selection

variable (P : Selection V μ)

/-- Exterior nonpositivity passes through disorder averaging and local convergence. -/
theorem exterior_nonpos (A : Finset V) (y : V) (hy : y ∉ A) :
    ∫ ω in P.cluster A, P.q y ω * P.q P.root ω ∂μ ≤ 0 := by
  obtain ⟨v, _, ht⟩ := P.regions A y hy
  exact le_of_tendsto ht (.of_forall fun n ↦ (v n).exterior_nonpos)

/-- Assemble the limiting law with the signs derived from finite regions. -/
def limit : Limit V μ where
  root := P.root
  inv := P.inv
  sub := P.sub
  q := P.q
  meas := P.meas
  bound := P.bound
  box := P.box
  growing := P.growing
  spatial := P.spatial
  cluster := P.cluster
  event := P.event
  disjoint := P.disjoint
  sign := P.exterior_nonpos

/-- The discontinuous cutoff test is needed only at non-atomic levels. -/
theorem singleton {M : ℝ} (hM : 0 < M) (hz : μ {ω | P.g ω = M} = 0) :
    P.limit.Singleton {ω | P.g ω ≤ M} (Limit.gamma M) := by
  intro y hy
  obtain ⟨v, hi, ht, hc⟩ := P.stars y hy
  obtain ⟨hj, hu⟩ := hc M hM hz
  exact le_of_tendsto_of_tendsto' ht (hu.const_mul (Limit.gamma M)).neg
    fun n ↦ (v n).singleton_le M (hi n) (hj n)

variable [IsProbabilityMeasure μ]

theorem cutoffs : P.limit.Cutoffs :=
  P.limit.cutoffs_of_nonatom P.g P.measurable_g (fun _ hM ↦ P.singleton hM)

/-- The strict moment comparisons require no reverse implication or first moment of g. -/
theorem strict_moments [Countable V] (hq : 0 < P.limit.q2) :
    P.limit.qs < 0 ∧ P.limit.qd ^ 2 / P.limit.q2 ≤ P.limit.d2 ∧
      P.limit.q2 < P.limit.qd ^ 2 / P.limit.q2 :=
  P.limit.strict_moments P.cutoffs hq

theorem order_iff [Countable V] (hb : ∀ ω, P.q P.root ω = 1 ∨ P.q P.root ω = -1)
    (reverse : 0 < μ {ω | P.limit.density 1 ω ≠ P.limit.density (-1) ω} → 0 < P.limit.q2) :
    0 < P.limit.q2 ↔ 0 < P.limit.d2 :=
  P.limit.order_iff_of_reverse hb P.cutoffs reverse

/-- Approach the deterministic bound from above. It may itself be an atom, so the
convergence assumption for cutoff observables need not hold at the endpoint. -/
theorem bounded_singleton {M : ℝ} (hM : 0 < M) (hg : ∀ᵐ ω ∂μ, P.g ω ≤ M) :
    P.limit.Singleton Set.univ (Limit.gamma M) := by
  have hd := (Measure.countable_meas_level_set_pos (μ := μ) P.measurable_g).dense_compl ℝ
  have hN (n : ℕ) : ∃ N : ℝ, M < N ∧ N < M + 1 / (n + 1 : ℝ) ∧ μ {ω | P.g ω = N} = 0 := by
    have hlt : M < M + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨N, hn, hlo, hhi⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hlt)
    exact ⟨N, hlo, hhi, nonpos_iff_eq_zero.mp (le_of_not_gt hn)⟩
  choose N hlo hhi hz using hN
  have ht : Tendsto N atTop (𝓝 M) := by
    have hu : Tendsto (fun n : ℕ ↦ M + 1 / (n + 1 : ℝ)) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n ↦ (hlo n).le) (fun n ↦ (hhi n).le)
  have hc : ContinuousAt Limit.gamma M := by
    have he : Real.exp (2 * M) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
    exact continuousAt_const.div
      (((continuousAt_const.mul continuousAt_id).rexp).sub continuousAt_const) he
  intro y hy
  refine ge_of_tendsto' ((hc.tendsto.comp ht).mul_const _).neg fun n ↦ ?_
  have hu : {ω | P.g ω ≤ N n} =ᵐ[μ] Set.univ := by
    filter_upwards [hg] with ω hω using iff_of_true (hω.trans (hlo n).le) (Set.mem_univ ω)
  rw [← setIntegral_congr_set hu]
  exact P.singleton (hM.trans (hlo n)) (hz n) y hy

theorem bounded_moments [Countable V] {M : ℝ} (hM : 0 < M) (hg : ∀ᵐ ω ∂μ, P.g ω ≤ M) :
    (Real.tanh M)⁻¹ * P.limit.q2 ≤ P.limit.qd ∧
      ((Real.tanh M)⁻¹) ^ 2 * P.limit.q2 ≤ P.limit.d2 :=
  P.limit.bounded_moments hM (P.bounded_singleton hM hg)

/-- The bounded-coupling conclusion with the coefficient of equation (3). -/
theorem bounded_couplings [Countable V] {d : ℕ} {β b : ℝ} (hd : 0 < d) (hβ : 0 < β) (hb : 0 < b)
    {E : Type*} [Fintype E] (hcard : Fintype.card E = 2 * d)
    (J : E → Ω → ℝ) (hJ : ∀ e, ∀ᵐ ω ∂μ, |J e ω| ≤ b)
    (hg : ∀ᵐ ω ∂μ, P.g ω = ∑ e, β * |J e ω|) :
    (Real.tanh (2 * d * β * b))⁻¹ * P.limit.q2 ≤ P.limit.qd ∧
      ((Real.tanh (2 * d * β * b))⁻¹) ^ 2 * P.limit.q2 ≤ P.limit.d2 := by
  refine P.bounded_moments (by positivity) ?_
  filter_upwards [hg, ae_all_iff.mpr hJ] with ω he hω
  rw [he]
  calc
    _ ≤ ∑ _ : E, β * b := sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hω e) hβ.le
    _ = _ := by simp [hcard, mul_assoc]

end Selection
end StatMech.CMR
