module

public import StatMech.CMR.Transfer

/-!
# From blue imbalance to site overlap through odd channels

The finite inputs are the radius expansion after averaging the activation coins, the
replica identities for each fixed box, and the odd-to-site estimate at each displacement.
The proof takes the torus limit before increasing the box and removes the comparison tail
only after the site moment vanishes. No independence of replicas in the selected law is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology

namespace StatMech.CMR

variable {V Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {L : Limit V μ}

/-- A bounded observable and its translates with the spatial ergodic theorem as input. -/
structure SpatialField (L : Limit V μ) where
  field : V → Ω → ℝ
  meas : ∀ x, Measurable (field x)
  bound : ∀ x ω, |field x ω| ≤ 1
  spatial : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ spatialMean field (L.box n) ω) atTop
    (𝓝 (μ[field L.root | L.inv] ω))

namespace SpatialField

variable (F : SpatialField L)

def site (L : Limit V μ) : SpatialField L := ⟨L.q, L.meas, L.bound, L.spatial⟩

def proj := μ[F.field L.root | L.inv]

def moment : ℝ := ∫ ω, F.proj ω ^ 2 ∂μ

def pair (x : V) : ℝ := ∫ ω, F.field L.root ω * F.field x ω ∂μ

def boxMoment (n : ℕ) : ℝ := ∫ ω, spatialMean F.field (L.box n) ω ^ 2 ∂μ

private theorem mean_bound (B : Finset V) (ω : Ω) :
    |spatialMean F.field B ω| ≤ 1 := by
  by_cases h : B.card = 0
  · simp [spatialMean, h]
  rw [spatialMean, abs_div, abs_of_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)), one_mul]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun y (_ : y ∈ B) ↦ F.bound y ω)).trans (by simp))

private theorem mean_meas (B : Finset V) : Measurable (spatialMean F.field B) :=
  (measurable_fun_sum _ fun y _ ↦ F.meas y).div_const _

private theorem proj_bound : ∀ᵐ ω ∂μ, ‖F.proj ω‖ ≤ 1 := by
  simp only [Real.norm_eq_abs, proj]
  exact ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall (F.bound L.root))

theorem proj_zero (h : F.moment ≤ 0) : F.proj =ᵐ[μ] 0 := by
  have hi : Integrable F.proj μ := integrable_condExp
  have hs : Integrable (fun ω ↦ F.proj ω ^ 2) μ := by
    simpa only [sq] using hi.mul_bdd hi.aestronglyMeasurable F.proj_bound
  have hn : 0 ≤ fun ω ↦ F.proj ω ^ 2 := fun ω ↦ sq_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg hn hs).mp (le_antisymm h (integral_nonneg hn))
  filter_upwards [he] with ω hω using by simpa using hω

variable [IsProbabilityMeasure μ]

theorem root_int : Integrable (F.field L.root) μ :=
  Integrable.of_bound (F.meas _).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by simpa using F.bound L.root ω)

/-- Squaring spatial averages and taking a root pairing give the same limit. -/
theorem tendsto_boxMoment : Tendsto F.boxMoment atTop (𝓝 F.moment) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((F.mean_meas (L.box n)).pow_const 2).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    refine .of_forall fun ω ↦ ?_
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (F.mean_bound _ _)
  · filter_upwards [F.spatial] with ω hω using hω.pow 2

theorem tendsto_pair :
    Tendsto (fun n ↦ (∑ x ∈ L.box n, F.pair x) / (L.box n).card) atTop (𝓝 F.moment) := by
  have hi (x : V) : Integrable (fun ω ↦ F.field L.root ω * F.field x ω) μ :=
    F.root_int.mul_bdd (c := 1) (F.meas x).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa using F.bound x ω)
  have hp : F.moment = ∫ ω, F.field L.root ω * F.proj ω ∂μ := by
    have h := condExp_stronglyMeasurable_mul_of_bound L.sub
      stronglyMeasurable_condExp F.root_int 1 F.proj_bound
    have he := (integral_congr_ae h.symm).trans (integral_condExp L.sub)
    simpa only [moment, sq, proj, Pi.mul_apply, mul_comm] using he
  rw [hp]
  have ht : Tendsto (fun n ↦ ∫ ω, F.field L.root ω * spatialMean F.field (L.box n) ω ∂μ)
      atTop (𝓝 (∫ ω, F.field L.root ω * F.proj ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖F.field L.root ω‖)
      (fun n ↦ ((F.meas _).mul (F.mean_meas (L.box n))).aestronglyMeasurable)
      F.root_int.norm ?_ ?_
    · intro n
      refine .of_forall fun ω ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (spatialMean _ _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (F.mean_bound _ _)
    · filter_upwards [F.spatial] with ω hω using tendsto_const_nhds.mul hω
  simpa only [pair, spatialMean, ← mul_div_assoc, mul_sum, integral_div,
    integral_finsetSum _ (fun x _ ↦ hi x)] using ht

/-- Centered activation noise has no invariant component when the root is uncorrelated
with all but finitely many translates. -/
theorem zero_of_finite_range (A : Finset V) (h : ∀ x ∉ A, F.pair x = 0) :
    F.proj =ᵐ[μ] 0 := by
  classical
  have hc : Tendsto (fun n ↦ ((L.box n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp L.growing
  apply F.proj_zero
  refine le_of_tendsto_of_tendsto' F.tendsto_pair
    ((tendsto_const_nhds (x := ∑ x ∈ A, |F.pair x|)).div_atTop hc) fun n ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ x ∈ L.box n ∩ A, F.pair x :=
      sum_le_sum_of_subset_of_nonpos inter_subset_left fun x hx hn ↦
        (h x fun ha ↦ hn (mem_inter.mpr ⟨hx, ha⟩)).le
    _ ≤ ∑ x ∈ L.box n ∩ A, |F.pair x| := sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ abs_nonneg _

end SpatialField
/-- The quantitative comparison is required at each fixed displacement. C may diverge
as the disorder cutoff increases. Only the additive tail must go to zero. -/
structure OddChannel (L : Limit V μ) where
  obs : SpatialField L
  support : Finset V
  odd : Odd support.card
  translate : V → V → V
  product : ∀ x ω, obs.field x ω = ∏ i ∈ support, L.q (translate x i) ω
  C : ℕ → ℝ
  tail : ℕ → ℝ
  vanishing : Tendsto tail atTop (𝓝 0)
  compare : ∀ M x, obs.pair x ≤ C M * (SpatialField.site L).pair x + tail M

namespace OddChannel

variable [IsProbabilityMeasure μ] (A : OddChannel L)

theorem comparison (M : ℕ) : A.obs.moment ≤ A.C M * L.q2 + A.tail M := by
  have ht := ((SpatialField.site L).tendsto_pair.const_mul (A.C M)).add_const (A.tail M)
  refine le_of_tendsto_of_tendsto A.obs.tendsto_pair ht ?_
  filter_upwards [L.growing.eventually (eventually_gt_atTop 0)] with n hn
  have hc : 0 < ((L.box n).card : ℝ) := Nat.cast_pos.mpr hn
  have h := sum_le_sum (fun x (_ : x ∈ L.box n) ↦ A.compare M x)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  rw [div_le_iff₀ hc, add_mul, mul_assoc, div_mul_cancel₀ _ hc.ne', mul_comm (A.tail M)]
  exact h

theorem zero (h : L.q2 = 0) : A.obs.moment ≤ 0 := by
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds A.vanishing fun M ↦ ?_
  simpa [h] using A.comparison M

end OddChannel

/-- A box of translates in one finite torus at fixed disorder. The two rows of spin
observables are sampled on independent copies of the same finite Gibbs law. -/
structure ReplicaBox where
  sites : ℕ
  states : ℕ
  w : Weight (Fin states)
  a : Fin sites → Fin states → ℝ
  b : Fin sites → Fin states → ℝ
  c : Fin sites → ℝ
  bound : ∀ i, |c i| ≤ 1

namespace ReplicaBox

variable (B : ReplicaBox)

/-- The two-replica mean square, normalized by the box size only. -/
def square (u v : Fin B.sites → Fin B.states → ℝ) (c : Fin B.sites → ℝ) : ℝ :=
  B.w.expect fun σ ↦ B.w.expect fun τ ↦
    ((∑ i, c i * u i σ * v i τ) / B.sites) ^ 2

def left := B.square B.a B.a 1

def right := B.square B.b B.b 1

def mixed := B.square B.a B.b B.c

def corr (u : Fin B.sites → Fin B.states → ℝ) (i j : Fin B.sites) :=
  B.w.expect fun σ ↦ u i σ * u j σ

private theorem expect_sum {X I : Type*} [Fintype X] [Fintype I]
    (w : Weight X) (f : I → X → ℝ) :
    w.expect (fun σ ↦ ∑ i, f i σ) = ∑ i, w.expect (f i) := by
  simp only [Weight.expect, smul_eq_mul, mul_sum]
  rw [sum_comm]

private theorem expect_mul {X : Type*} [Fintype X] (w : Weight X) (c : ℝ) (f : X → ℝ) :
    w.expect (fun σ ↦ c * f σ) = c * w.expect f := w.expect_smul c f

/-- Replica independence turns the box square into a double sum of products of
one-replica correlations. -/
theorem square_eq (u v : Fin B.sites → Fin B.states → ℝ) (c : Fin B.sites → ℝ) :
    B.square u v c = ((B.sites : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, c i * c j * B.corr u i j * B.corr v i j := by
  have he (σ τ) :
      ((∑ i, c i * u i σ * v i τ) / B.sites) ^ 2 =
        ((B.sites : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, (c i * c j * (u i σ * u j σ)) * (v i τ * v j τ) := by
    rw [div_pow, div_eq_inv_mul, sq (∑ _, _)]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have he' (i j) :
      B.w.expect (fun σ ↦ c i * c j * (u i σ * u j σ) * B.corr v i j) =
        c i * c j * B.corr u i j * B.corr v i j := by
    simp_rw [mul_comm _ (B.corr v i j), expect_mul]
    rfl
  unfold square
  simp_rw [he, expect_mul, expect_sum, expect_mul]
  change _ * (∑ i, ∑ j, B.w.expect
    (fun σ ↦ c i * c j * (u i σ * u j σ) * B.corr v i j)) = _
  simp_rw [he']

theorem compare : 2 * B.mixed ≤ B.left + B.right := by
  unfold mixed left right
  rw [square_eq, square_eq, square_eq, mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  simp only [mul_sum, ← sum_add_distrib, Pi.one_apply, one_mul]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have hc : |B.c i * B.c j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (B.bound j)).trans (B.bound i)
  have hx : (B.c i * B.c j) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hc
  nlinarith [sq_nonneg (B.c i * B.c j * B.corr B.a i j - B.corr B.b i j),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (B.corr B.a i j))]

end ReplicaBox

/-- All three fixed-box moments come from the same disorder law and spin experiment. -/
def ReplicaForm (a b m : ℝ) : Prop :=
  ∃ v : Volume ReplicaBox, v.integrable ReplicaBox.left ∧ v.integrable ReplicaBox.right ∧
    v.integrable ReplicaBox.mixed ∧ a = v.average ReplicaBox.left ∧
    b = v.average ReplicaBox.right ∧ m = v.average ReplicaBox.mixed

theorem ReplicaForm.bound {a b m : ℝ} (h : ReplicaForm a b m) : 2 * m ≤ a + b := by
  obtain ⟨v, ha, hb, hm, rfl, rfl, rfl⟩ := h
  unfold Volume.average
  unfold Volume.integrable at ha hb hm
  rw [← integral_const_mul, ← integral_add ha hb]
  exact integral_mono (hm.const_mul 2) (ha.add hb) fun J ↦ (v.sample J).compare

/-- A mixed odd-odd term in the local expansion. Its three second moments are limits
of the same finite-volume replica experiment for every fixed box. -/
structure MixedTerm (L : Limit V μ) where
  left : OddChannel L
  right : OddChannel L
  obs : SpatialField L
  fixedBox : ∀ n, ∃ a b m : ℕ → ℝ,
    Tendsto a atTop (𝓝 (left.obs.boxMoment n)) ∧
    Tendsto b atTop (𝓝 (right.obs.boxMoment n)) ∧
    Tendsto m atTop (𝓝 (obs.boxMoment n)) ∧
    ∀ᶠ k in atTop, ReplicaForm (a k) (b k) (m k)

namespace MixedTerm

variable (T : MixedTerm L)

theorem box_bound (n : ℕ) :
    2 * T.obs.boxMoment n ≤ T.left.obs.boxMoment n + T.right.obs.boxMoment n := by
  obtain ⟨a, b, m, ha, hb, hm, hr⟩ := T.fixedBox n
  exact le_of_tendsto_of_tendsto (hm.const_mul 2) (ha.add hb) (hr.mono fun _ h ↦ h.bound)

variable [IsProbabilityMeasure μ]

theorem bound : 2 * T.obs.moment ≤ T.left.obs.moment + T.right.obs.moment :=
  le_of_tendsto_of_tendsto' (T.obs.tendsto_boxMoment.const_mul 2)
    (T.left.obs.tendsto_boxMoment.add T.right.obs.tendsto_boxMoment) T.box_bound

theorem zero (h : L.q2 = 0) : T.obs.proj =ᵐ[μ] 0 := by
  apply T.obs.proj_zero
  linarith [T.bound, T.left.zero h, T.right.zero h]

end MixedTerm

/-- Each signed radius event decomposes into a finite odd-spin expansion and a centered
activation residual. Distant translates use disjoint coins, giving finite-range covariance. -/
structure OddExpansion (L : Limit V μ) where
  arm : ℕ → Set Ω
  event : ∀ R, MeasurableSet (arm R)
  approach : ∀ᵐ ω ∂μ, ∀ᶠ R in atTop, ω ∈ arm R ↔ ω ∉ L.finiteSites
  count : ℕ → ℕ
  term : ∀ R, Fin (count R) → MixedTerm L
  noise : ℕ → SpatialField L
  range : ∀ R, ∃ A : Finset V, ∀ x ∉ A, (noise R).pair x = 0
  expansion : ∀ R, (arm R).indicator (L.q L.root) =ᵐ[μ]
    (noise R).field L.root + ∑ i, (term R i).obs.field L.root

namespace OddExpansion

variable [IsProbabilityMeasure μ] (H : OddExpansion L)

/-- The centered activation noise disappears after invariant projection. -/
theorem coins (R : ℕ) : μ[(H.arm R).indicator (L.q L.root) | L.inv] =ᵐ[μ]
    μ[∑ i, (H.term R i).obs.field L.root | L.inv] := by
  obtain ⟨A, hA⟩ := H.range R
  have hi := integrable_finsetSum' univ fun i _ ↦ (H.term R i).obs.root_int
  refine (condExp_congr_ae (H.expansion R)).trans
    ((condExp_add (H.noise R).root_int hi L.inv).trans ?_)
  filter_upwards [(H.noise R).zero_of_finite_range A hA] with ω hω
  simp only [SpatialField.proj, Pi.zero_apply] at hω
  rw [Pi.add_apply, hω, zero_add]

/-- Under vanishing ordinary order every fixed-radius projection vanishes. -/
theorem arm_zero (h : L.q2 = 0) (R : ℕ) :
    μ[(H.arm R).indicator (L.q L.root) | L.inv] =ᵐ[μ] 0 := by
  refine (H.coins R).trans ((condExp_finsetSum
    (fun i (_ : i ∈ univ) ↦ (H.term R i).obs.root_int) L.inv).trans ?_)
  have hz := ae_all_iff.mpr (fun i ↦ (H.term R i).zero h)
  filter_upwards [hz] with ω hω
  rw [Finset.sum_apply]
  exact sum_eq_zero fun i _ ↦ hω i

include H

/-- Dominated convergence for conditional expectations transfers vanishing projections
to the infinite-cluster event. This avoids any assumption about cluster size moments. -/
theorem infinite_zero (h : L.q2 = 0) :
    μ[L.finiteSitesᶜ.indicator (L.q L.root) | L.inv] =ᵐ[μ] 0 := by
  let fs := fun R ↦ (H.arm R).indicator (L.q L.root)
  have hi := (SpatialField.site L).root_int
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun R ↦ fs R ω) atTop
      (𝓝 (L.finiteSitesᶜ.indicator (L.q L.root) ω)) := by
    filter_upwards [H.approach] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with R hR
    by_cases hf : ω ∈ L.finiteSites
    · have hh : ω ∉ H.arm R := fun hr ↦ (hR.mp hr) hf
      simp [fs, hf, hh]
    · have hh := hR.mpr hf
      simp [fs, hf, hh]
  rw [← condExp_zero (m := L.inv) (μ := μ) (E := ℝ)]
  refine tendsto_condExp_unique fs (fun _ ↦ (0 : Ω → ℝ)) _ _
    (fun R ↦ hi.indicator (H.event R)) (fun _ ↦ integrable_zero _ _ _)
    ht (.of_forall fun _ ↦ tendsto_const_nhds) _ hi.norm (fun _ ↦ 0) (integrable_const _)
    (fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    (fun _ ↦ .of_forall fun _ ↦ by simp) ?_
  intro R
  rw [condExp_zero]
  exact H.arm_zero h R

variable [Countable V]

/-- Vanishing ordinary overlap order forces the signed infinite-cluster projection to
vanish almost surely. This is a statement about laws, with no pointwise inclusion of events. -/
theorem D_zero (h : L.q2 = 0) : L.D =ᵐ[μ] 0 := by
  have hi : Integrable (L.q L.root) μ := (SpatialField.site L).root_int
  have hf : MeasurableSet L.finiteSites := MeasurableSet.iUnion L.event
  have he : L.finiteSitesᶜ.indicator (L.q L.root) =
      L.q L.root - L.finiteSites.indicator (L.q L.root) := by
    funext ω
    by_cases hw : ω ∈ L.finiteSites <;> simp [hw]
  have hz := H.infinite_zero h
  rw [he] at hz
  exact (condExp_sub hi (hi.indicator hf) L.inv).symm.trans hz

theorem reverse (h : 0 < L.d2) : 0 < L.q2 := by
  by_contra! hn
  have hq : L.q2 = 0 := le_antisymm hn (integral_nonneg fun _ ↦ sq_nonneg _)
  have he : L.d2 = 0 := by
    unfold Limit.d2
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [H.D_zero hq] with ω hω using by simp [hω]
  exact h.ne' he

end OddExpansion

/-- The two implications with finite-volume convergence and the odd-sector inputs
explicit. No hypothesis that imbalance already implies site order is required. -/
theorem Selection.order_iff_of_expansion [IsProbabilityMeasure μ] [Countable V]
    (P : Selection V μ) (H : OddExpansion P.limit) :
    0 < P.limit.q2 ↔ 0 < P.limit.d2 :=
  P.limit.order_iff P.cutoffs H.reverse

end StatMech.CMR
