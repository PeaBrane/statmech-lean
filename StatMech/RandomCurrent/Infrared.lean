module

public import StatMech.RandomCurrent.Criterion
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two routes to the finite-set criterion (1.12) in Aizenman–Duminil-Copin–Sidoravicius.
The pointwise infrared bound from the one-arm paper gives sparse witnesses with an explicit
rate. The averaged route takes the volume limit before the critical temperature limit in
(3.13)–(3.19), without imposing any pointwise decay on critical correlations. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace StatMech.RandomCurrent

variable {V : Type*}

/-- Greedily avoid all the closed balls about previously chosen sites. -/
theorem exists_separated_finset [MetricSpace V] [ProperSpace V] [DiscreteTopology V]
    [Infinite V] (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : Finset V, B.card = n ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → r < dist x y := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB, hsep⟩ := ih
    obtain ⟨z, hz⟩ := (B.isCompact_biUnion fun x _ =>
      isCompact_closedBall x r).finite_of_discrete.exists_notMem
    have hfar (x) (hx : x ∈ B) : r < dist z x := by
      exact lt_of_not_ge fun h =>
        hz (Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall.mpr h⟩)
    have hnot : z ∉ B := fun h => (hfar z h).not_ge (by simpa using hr)
    refine ⟨insert z B, by rw [card_insert_of_notMem hnot, hB], ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx'
    · rcases mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact hfar y hy'
    · rcases mem_insert.mp hy with rfl | hy'
      · rw [dist_comm]; exact hfar x hx'
      · exact hsep x hx' y hy' hxy

/-- On a separated set there is one diagonal contribution per row. -/
theorem sum_pair_le_of_off_diag {C : V → V → ℝ} (B : Finset V) {K δ : ℝ}
    (hδ : 0 ≤ δ) (hdiag : ∀ x ∈ B, C x x ≤ K)
    (hoff : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → C x y ≤ δ) :
    ∑ x ∈ B, ∑ y ∈ B, C x y ≤ (B.card : ℝ) * (K + B.card * δ) := by
  classical
  have row (x) (hx : x ∈ B) : ∑ y ∈ B, C x y ≤ K + B.card * δ := by
    calc
      _ ≤ ∑ y ∈ B, ((if x = y then K else 0) + δ) := by
        refine sum_le_sum fun y hy => ?_
        by_cases h : x = y
        · subst y
          rw [ite_eq_left rfl]
          exact (hdiag x hx).trans (le_add_of_nonneg_right hδ)
        · rw [ite_eq_right h, zero_add]
          exact hoff x hx y hy h
      _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_const, nsmul_eq_mul]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum row

/-- At spacing greater than `n`, the infrared upper bound with exponent at least one
gives a set of `n` sites whose average correlation is at most `2 * K / n`. -/
theorem sparse_ir_bound [MetricSpace V] [ProperSpace V] [DiscreteTopology V] [Infinite V]
    {C : V → V → ℝ} {s : ℕ} {K : ℝ} (hs : 1 ≤ s) (hK : 0 ≤ K)
    (h : ∀ x y, C x y ≤ K / (max 1 (dist x y)) ^ s) {n : ℕ} (hn : 0 < n) :
    ∃ B : Finset V, B.card = n ∧ ∑ x ∈ B, ∑ y ∈ B, C x y ≤ 2 * K * n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨B, hB, hsep⟩ := exists_separated_finset (V := V) n hn'.le
  have hd (x : V) (_ : x ∈ B) : C x x ≤ K := by simpa using h x x
  have ho (x) (hx : x ∈ B) (y) (hy : y ∈ B) (hxy : x ≠ y) : C x y ≤ K / n := by
    apply (h x y).trans
    refine div_le_div_of_nonneg_left hK hn' ?_
    calc
      (n : ℝ) ≤ max 1 (dist x y) := (hsep x hx y hy hxy).le.trans (le_max_right _ _)
      _ = max 1 (dist x y) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hs
  refine ⟨B, hB, (sum_pair_le_of_off_diag B (div_nonneg hK hn'.le) hd ho).trans ?_⟩
  rw [hB, mul_div_cancel₀ K hn'.ne']
  exact le_of_eq (by ring)

/-- The one-arm paper's pointwise infrared estimate, translated to all pairs, implies
the vanishing averaged free correlation condition in ADS. -/
theorem vanishing_of_ir {d : ℕ} {C : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {K : ℝ}
    (hd : 3 ≤ d) (hK : 0 ≤ K)
    (h : ∀ x y, C x y ≤ K / (max 1 (dist x y)) ^ (d - 2)) : Vanishing C := by
  let : NeZero d := ⟨by omega⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨B, hB, hc⟩ := sparse_ir_bound (by omega) hK h (n := n) (by exact_mod_cast hn')
  refine ⟨B, card_pos.mp (by rw [hB]; exact_mod_cast hn'), hc.trans_lt ?_⟩
  rw [hB, sq, ← mul_assoc, mul_comm ε]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hn) hn'

theorem vanishing_of_ir_three {C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x y, C x y ≤ K / max 1 (dist x y)) : Vanishing C :=
  vanishing_of_ir (le_refl 3) hK fun x y => by simpa using h x y

/-- Passing a pointwise limit through the pair test on a fixed finite set. -/
theorem tendsto_pair_sum {ι : Type*} {l : Filter ι} {f : ι → V → V → ℝ}
    {g : V → V → ℝ} (B : Finset V) (hf : ∀ x y, Tendsto (fun i => f i x y) l (𝓝 (g x y))) :
    Tendsto (fun i => ∑ x ∈ B, ∑ y ∈ B, f i x y) l (𝓝 (∑ x ∈ B, ∑ y ∈ B, g x y)) :=
  tendsto_finsetSum B fun x _ => tendsto_finsetSum B fun y _ => hf x y

/-- ADS (3.19). The hypotheses are the finite-volume Gaussian domination estimate
for indicator tests, the comparison of free with periodic correlations, and the limits
(3.15), (3.17), (3.18). The finite matrices need only obey the inequalities when the
test set fits inside the volume. -/
theorem averaged_ir_of_zero_mode {βc : ℝ} (hβc : 0 < βc)
    {free torus : ℝ → ℕ → V → V → ℝ} {bulk : ℝ → V → V → ℝ}
    {green : ℕ → V → V → ℝ} {G C : V → V → ℝ} {zeroMode : ℝ → ℕ → ℝ}
    (hdom : ∀ β ∈ Set.Ioo 0 βc, ∀ B : Finset V, ∀ᶠ L in atTop,
      ∑ x ∈ B, ∑ y ∈ B, torus β L x y ≤
        (1 / (2 * β)) * (∑ x ∈ B, ∑ y ∈ B, green L x y) + zeroMode β L * (B.card : ℝ)^2)
    (hcomp : ∀ β ∈ Set.Ioo 0 βc, ∀ x y, ∀ᶠ L in atTop, free β L x y ≤ torus β L x y)
    (hG : ∀ x y, Tendsto (fun L => green L x y) atTop (𝓝 (G x y)))
    (hz : ∀ β ∈ Set.Ioo 0 βc, Tendsto (zeroMode β) atTop (𝓝 0))
    (hfree : ∀ β ∈ Set.Ioo 0 βc, ∀ x y, Tendsto (fun L => free β L x y) atTop (𝓝 (bulk β x y)))
    (hc : ∀ x y, Tendsto (fun β => bulk β x y) (𝓝[<] βc) (𝓝 (C x y))) (B : Finset V) :
    ∑ x ∈ B, ∑ y ∈ B, C x y ≤ (1 / (2 * βc)) * ∑ x ∈ B, ∑ y ∈ B, G x y := by
  have hscale : Tendsto (fun β : ℝ => 1 / (2 * β)) (𝓝[<] βc) (𝓝 (1 / (2 * βc))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_id) (by positivity)
  apply le_of_tendsto_of_tendsto (tendsto_pair_sum B hc) (hscale.mul_const _)
  filter_upwards [Ioo_mem_nhdsLT hβc] with β hβ
  have hlim := ((tendsto_pair_sum B hG).const_mul (1 / (2 * β))).add
    ((hz β hβ).mul_const ((B.card : ℝ) ^ 2))
  rw [zero_mul, add_zero] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_pair_sum B (hfree β hβ)) hlim
  have hpair : ∀ᶠ L in atTop, ∀ x ∈ B, ∀ y ∈ B, free β L x y ≤ torus β L x y :=
    (eventually_all_finset B).mpr fun x _ =>
      (eventually_all_finset B).mpr fun y _ => hcomp β hβ x y
  filter_upwards [hpair, hdom β hβ B] with L hp hL
  exact le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => hp x hx y hy) hL

/-- A vanishing Green kernel in the sense of (3.16) transfers to the free correlation
through an averaged bound. The witnesses need not be boxes. -/
theorem vanishing_of_green_domination {G C : V → V → ℝ} {a : ℝ} (ha : 0 < a)
    (hdom : ∀ B : Finset V, ∑ x ∈ B, ∑ y ∈ B, C x y ≤ a * ∑ x ∈ B, ∑ y ∈ B, G x y)
    (hG : Vanishing G) : Vanishing C := by
  intro ε hε
  obtain ⟨B, hB, hsum⟩ := hG (ε / a) (div_pos hε ha)
  refine ⟨B, hB, (hdom B).trans_lt ?_⟩
  simpa only [← mul_assoc, mul_div_cancel₀ ε ha.ne'] using mul_lt_mul_of_pos_left hsum ha

theorem vanishing_of_green_limit {G : V → V → ℝ} {B : ℕ → Finset V}
    (hB : ∀ᶠ n in atTop, (B n).Nonempty)
    (hG : Tendsto (fun n => (∑ x ∈ B n, ∑ y ∈ B n, G x y) / ((B n).card : ℝ)^2)
      atTop (𝓝 0)) : Vanishing G := by
  intro ε hε
  obtain ⟨n, hn, hlt⟩ := (hB.and (hG.eventually (gt_mem_nhds hε))).exists
  have hn' : 0 < ((B n).card : ℝ) := by exact_mod_cast card_pos.mpr hn
  exact ⟨B n, hn, (div_lt_iff₀ (pow_pos hn' 2)).mp hlt⟩

/-- A displacement kernel that vanishes at infinity has vanishing pair averages
on every sequence of finite sets with diverging cardinality. This gives (3.16)
without requiring a particular shape of the averaging window. -/
theorem pair_average_tendsto_zero [AddGroup V] {g : V → ℝ}
    (hg : Tendsto g cofinite (𝓝 0)) {B : ℕ → Finset V}
    (hB : Tendsto (fun n => (B n).card) atTop atTop) :
    Tendsto (fun n => (∑ x ∈ B n, ∑ y ∈ B n, g (x - y)) / ((B n).card : ℝ)^2)
      atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  have hsmall : {x | ¬dist (g x) 0 < ε / 2}.Finite := Metric.tendsto_nhds.mp hg _ hδ
  let S := hsmall.toFinset
  let M := ∑ z ∈ S, |g z|
  have row (A : Finset V) (x : V) :
      |∑ y ∈ A, g (x - y)| ≤ M + A.card * (ε / 2) := by
    let D := A.image (fun y => x - y)
    calc
      _ ≤ ∑ y ∈ A, |g (x - y)| := abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ D, |g z| := by
        exact (sum_image (s := A) (f := fun z => |g z|)
          (sub_right_injective (b := x)).injOn).symm
      _ = (∑ z ∈ D ∩ S, |g z|) + ∑ z ∈ D \ S, |g z| :=
        (sum_inter_add_sum_sdiff D S _).symm
      _ ≤ M + A.card * (ε / 2) := by
        refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun _ _ _ => abs_nonneg _)) ?_
        have hcard : (D \ S).card ≤ A.card := (card_le_card sdiff_subset).trans card_image_le
        calc
          _ ≤ ∑ _z ∈ D \ S, ε / 2 := by
            refine sum_le_sum fun z hz => ?_
            have hh := (mem_sdiff.mp hz).2
            simp [S] at hh
            exact hh.le
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ.le
  have hBr : Tendsto (fun n => ((B n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hB
  filter_upwards [hBr.eventually_gt_atTop 0, hBr.eventually_gt_atTop (M / (ε / 2))]
    with n hn hM
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hn 2), div_lt_iff₀ (pow_pos hn 2)]
  calc
    _ ≤ ∑ x ∈ B n, |∑ y ∈ B n, g (x - y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ B n, (M + (B n).card * (ε / 2)) := sum_le_sum fun x _ => row (B n) x
    _ < _ := by
      rw [sum_const, nsmul_eq_mul]
      have h := (div_lt_iff₀ hδ).mp hM
      calc
        _ < (B n).card * ((B n).card * (ε / 2) + (B n).card * (ε / 2)) :=
          mul_lt_mul_of_pos_left (add_lt_add_left h _) hn
        _ = _ := by ring

theorem vanishing_of_displacement_decay [AddGroup V] [Infinite V] {g : V → ℝ}
    (hg : Tendsto g cofinite (𝓝 0)) : Vanishing (fun x y => g (x - y)) := by
  choose B hB using Infinite.exists_subset_card_eq V
  have hcard : Tendsto (fun n => (B n).card) atTop atTop := by
    simp only [hB]
    exact tendsto_id
  exact vanishing_of_green_limit
    ((hcard.eventually_gt_atTop 0).mono fun _ h => card_pos.mp h)
    (pair_average_tendsto_zero hg hcard)

namespace NearestNeighbor

open MeasureTheory
open scoped Real FourierTransform RealInnerProductSpace

variable {d : ℕ}

abbrev Momentum (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Momenta in units of `2π`, so that Lebesgue measure on the zone has mass one. -/
def zone (d : ℕ) : Set (Momentum d) := {p | ∀ i, p i ∈ Set.Ico (-(1 / 2)) (1 / 2)}

theorem abs_le_of_mem_zone {p : Momentum d} (h : p ∈ zone d) (i : Fin d) :
    |p i| ≤ 1 / 2 := abs_le.mpr ⟨(h i).1, (h i).2.le⟩

theorem measurableSet_zone (d : ℕ) : MeasurableSet (zone d) := by
  unfold zone
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable measurableSet_Ico

/-- ADS (1.17) for unit coupling to the two neighbors along each coordinate. -/
def energy (p : Momentum d) : ℝ := 2 * ∑ i, (1 - Real.cos (2 * π * p i))

theorem energy_lower {p : Momentum d} (hp : p ∈ zone d) : 16 * ‖p‖ ^ 2 ≤ energy p := by
  rw [EuclideanSpace.real_norm_sq_eq, energy, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hr : |2 * π * p i| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul_of_nonneg_left (abs_le_of_mem_zone hp i) (by positivity)).trans (by linarith)
  have hi := Real.cos_le_one_sub_mul_cos_sq hr
  rw [show 2 / π ^ 2 * (2 * π * p i) ^ 2 = 8 * p i ^ 2 by
    field_simp
    ring] at hi
  linarith

/-- Inverse dispersion, extended by zero outside the momentum zone. -/
def density (p : Momentum d) : ℝ :=
  (zone d).indicator (fun q => (energy q)⁻¹) p

theorem density_bound (p : Momentum d) : ‖density p‖ ≤ ‖p‖ ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg (norm_nonneg p), Real.rpow_two]
  by_cases hp : p ∈ zone d
  · by_cases hz : p = 0
    · simp [hz, density, zone, energy]
    have h : ‖p‖ ^ 2 ≤ energy p :=
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 16)).trans (energy_lower hp)
    have hpos : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
    rw [density, Set.indicator_of_mem hp, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos.trans_le h))]
    exact inv_anti₀ hpos h
  · rw [density, Set.indicator_of_notMem hp, norm_zero]
    positivity

theorem integrable_zone_inverse_square (hd : 3 ≤ d) :
    IntegrableOn (fun p : Momentum d => ‖p‖ ^ (-(2 : ℝ))) (zone d) := by
  have hs : zone d ⊆ Metric.ball 0 (Real.sqrt d + 1) := by
    intro p h
    have hsq : ‖p‖ ^ 2 ≤ d := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          simpa using sq_le_sq' (a := p i) (b := 1) (by linarith [(h i).1])
            (by linarith [(h i).2])
        _ = _ := by simp
    rw [Metric.mem_ball, dist_zero_right]
    exact (Real.le_sqrt_of_sq_le hsq).trans_lt (lt_add_one _)
  have hdim : Module.finrank ℝ (Momentum d) = d := by simp [Momentum]
  apply IntegrableOn.mono_set _ hs
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_ ?_ ?_
  · rw [hdim]; omega
  · rw [hdim]; exact_mod_cast show 2 < d by omega
  · apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

theorem continuous_energy : Continuous (energy (d := d)) := by
  unfold energy
  fun_prop

/-- ADS (1.18), the integrability condition for nearest-neighbor transience. -/
theorem density_integrable (hd : 3 ≤ d) : Integrable (density (d := d)) := by
  apply (integrable_indicator_iff (measurableSet_zone d)).mpr
  exact (integrable_zone_inverse_square hd).mono'
    continuous_energy.measurable.inv.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_zone d)).mono fun p hp => by
      simpa only [density, Set.indicator_of_mem hp] using density_bound p)

/-- Reduced momentum paired with a vector of integer displacements. -/
def embed (x : Fin d → ℤ) : Momentum d := WithLp.toLp 2 (fun i => (x i : ℝ))

theorem tendsto_embed (d : ℕ) :
    Tendsto (embed (d := d)) cofinite (cocompact (Momentum d)) := by
  intro s hs
  obtain ⟨t, ht, hsub⟩ := mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := ht.isBounded.subset_closedBall 0
  apply ((isCompact_closedBall (0 : Fin d → ℤ) R).finite_of_discrete).subset
  intro x hx
  have hmem : embed x ∈ t := by
    by_contra h
    exact hx (hsub h)
  have hx' := Metric.mem_closedBall.mp (hR hmem)
  rw [Metric.mem_closedBall]
  refine le_trans ((dist_pi_le_iff (dist_nonneg (x := embed x) (y := 0))).mpr ?_) hx'
  intro i
  rw [← Int.dist_cast_real]
  simpa [embed] using PiLp.dist_apply_le (embed x) 0 i

/-- The real-space Green kernel (3.15) in reduced momentum coordinates. -/
def green (x : Fin d → ℤ) : ℝ :=
  ∫ p : Momentum d, Real.cos (2 * π * ⟪p, embed x⟫) * density p

theorem green_eq_fourier (hd : 3 ≤ d) (x : Fin d → ℤ) :
    green x = (𝓕 (fun p : Momentum d => (density p : ℂ)) (embed x)).re := by
  rw [Real.fourier_eq]
  have hf : Integrable (fun p : Momentum d => (density p : ℂ)) := (density_integrable hd).ofReal
  refine Eq.trans ?_ (integral_re ((Real.fourierIntegral_convergent_iff (embed x)).mpr hf))
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change _ = Complex.re _
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_neg, Real.cos_neg]

theorem green_decay (hd : 3 ≤ d) :
    Tendsto (green (d := d)) cofinite (𝓝 0) := by
  have h : Tendsto (𝓕 (fun p : Momentum d => (density p : ℂ)))
      (cocompact (Momentum d)) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  simpa only [Function.comp_def, Complex.zero_re, ← green_eq_fourier hd] using
    (Complex.continuous_re.tendsto 0).comp (h.comp (tendsto_embed d))

/-- Nearest-neighbor Green kernel input to the critical estimate in (3.19). -/
theorem vanishing_green (hd : 3 ≤ d) :
    Vanishing (fun x y : Fin d → ℤ => green (x - y)) := by
  let : NeZero d := ⟨by omega⟩
  exact vanishing_of_displacement_decay (green_decay hd)

end NearestNeighbor

end StatMech.RandomCurrent
