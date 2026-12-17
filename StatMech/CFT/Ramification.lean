module

public import StatMech.CFT.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
A local test for the three-state pair estimates on the cover ξ¹⁵ = zᵢ - zⱼ.
A possible spin term ξ⁻¹ L(z) need only cancel on the nearby diagonal. Analyticity
then gives a full factor of the separation, uniformly as the spectators vary.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech.ThreeState
variable {n : ℕ} {s : Fin n → Bool} {u : (Fin n → ℂ) → ℝ}
  {p : Fin n × Fin n} {y : Fin n → ℂ}

/-- Uniform control of an analytic coefficient vanishing on a pair diagonal.
The estimate holds for simultaneous perturbations of all coordinates. -/
theorem analytic_diagonal_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : (Fin n → ℂ) → E} (hL : AnalyticAt ℂ L y) (hy : y p.1 = y p.2)
    (hc : ∀ᶠ z in 𝓝 y, z p.1 = z p.2 → L z = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 y, ‖L z‖ ≤ K * ‖z p.1 - z p.2‖ := by
  obtain ⟨K, U, hU, hLip⟩ := hL.hasStrictFDerivAt.exists_lipschitzOnWith
  let π := fun z : Fin n → ℂ ↦ Function.update z p.1 (z p.2)
  have hπ : Continuous π := continuous_id.update p.1 (continuous_apply p.2)
  have ht : Tendsto π (𝓝 y) (𝓝 y) := by
    have he : π y = y := by simp [π, ← hy]
    simpa only [he] using (hπ.tendsto y)
  refine ⟨K, K.coe_nonneg, ?_⟩
  filter_upwards [hU, ht.eventually (eventually_mem_set.mpr hU), ht.eventually hc]
    with z hz hz' hc'
  have he : π z p.1 = π z p.2 := by
    by_cases hp : p.1 = p.2
    · rw [hp]
    simp [π, Ne.symm hp]
  have hdist : dist z (π z) ≤ ‖z p.1 - z p.2‖ := by
    refine (dist_pi_le_iff (norm_nonneg _)).mpr fun i ↦ ?_
    by_cases hi : i = p.1
    · simp [π, hi, dist_eq_norm]
    simp [π, hi]
  have h := hLip.dist_le_mul z hz (π z) hz'
  rw [hc' he, dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)

-- The branch choice only needs continuity at the origin.
private def root (a : ℂ) := a ^ (((15 : ℕ) : ℂ)⁻¹)

private theorem root_pow (a : ℂ) : root a ^ 15 = a :=
  Complex.cpow_nat_inv_pow a (by decide)

private theorem norm_root_zpow (a : ℂ) (k : ℤ) :
    ‖root a ^ k‖ = ‖a‖ ^ ((k : ℝ) / 15) := by
  rw [norm_zpow, root, Complex.norm_cpow_inv_nat,
    ← Real.rpow_mul_intCast (norm_nonneg _), Nat.cast_ofNat, div_eq_mul_inv, mul_comm]

private theorem tendsto_root (hy : y p.1 = y p.2) :
    Tendsto (fun z : Fin n → ℂ ↦ (z, root (z p.1 - z p.2))) (𝓝 y) (𝓝 (y, 0)) := by
  refine tendsto_id.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have ht : Tendsto (fun z : Fin n → ℂ ↦ ‖z p.1 - z p.2‖) (𝓝 y) (𝓝 0) := by
    simpa [hy] using (((continuous_apply p.1).sub (continuous_apply p.2)).norm.tendsto y)
  simpa only [root, Complex.norm_cpow_inv_nat, Real.zero_rpow (by norm_num :
    (((15 : ℕ) : ℝ)⁻¹) ≠ 0)] using
    ht.rpow_const (Or.inr (by norm_num : 0 ≤ ((15 : ℕ) : ℝ)⁻¹))

/-- Local expansion of the length in unitary coordinates. For equal charges the two
powers of ξ are −1 and 8. For opposite charges one may take L = 0, leaving a possible
pole of order 2. Only the residual column needs to be continuous on the cover. -/
def RamifiedAt (s : Fin n → Bool) (u : (Fin n → ℂ) → ℝ)
    (p : Fin n × Fin n) (y : Fin n → ℂ) : Prop :=
  ∃ (d : ℕ) (L : (Fin n → ℂ) → EuclideanSpace ℂ (Fin d))
    (R : ((Fin n → ℂ) × ℂ) → EuclideanSpace ℂ (Fin d)),
    AnalyticAt ℂ L y ∧ (∀ᶠ z in 𝓝 y, z p.1 = z p.2 → L z = 0) ∧
    ContinuousAt R (y, 0) ∧ ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Function.Injective w.1 →
      w.2 ^ 15 = w.1 p.1 - w.1 p.2 →
      u w.1 = ‖w.2 ^ (-1 : ℤ) • L w.1 + w.2 ^ (-order s p) • R w‖

-- The canceled spin channel has order at least 14/15, above both target exponents.
private theorem leading_bound {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : E} (hv : ‖v‖ ≤ K * ‖a‖)
    (s : Fin n → Bool) (p : Fin n × Fin n) :
    ‖root a ^ (-1 : ℤ) • v‖ ≤ K * ‖a‖ ^ (-(order s p : ℝ) / 15) := by
  have ha₀ := norm_pos_iff.mpr ha
  rw [norm_smul, norm_root_zpow]
  refine (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg ha₀.le _)).trans ?_
  rw [mul_left_comm, ← Real.rpow_add_one ha₀.ne']
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_ge ha₀ ha'
  unfold order
  split <;> norm_num

theorem RamifiedAt.bound (h : RamifiedAt s u p y) (hp : p ∈ pairs n) (hy : y p.1 = y p.2) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 y, Function.Injective z →
      u z ≤ M * ‖z p.1 - z p.2‖ ^ (-(order s p : ℝ) / 15) := by
  obtain ⟨d, L, R, hL, hc, hR, he⟩ := h
  obtain ⟨K, hK, hL'⟩ := analytic_diagonal_bound hL hy hc
  have ht := tendsto_root hy
  have hsmall : ∀ᶠ z in 𝓝 y, ‖z p.1 - z p.2‖ < 1 :=
    (((continuous_apply p.1).sub (continuous_apply p.2)).norm.continuousAt).eventually
      (gt_mem_nhds (by simp [hy]))
  refine ⟨K + (‖R (y, 0)‖ + 1), ?_⟩
  filter_upwards [hL', ht.eventually he, hsmall,
    (hR.norm.tendsto.comp ht).eventually (gt_mem_nhds (lt_add_one _))] with z hz he' hs hr
  intro hinj
  have hne := sub_ne_zero.mpr (hinj.ne (mem_filter.mp hp).2.ne)
  rw [he' hinj (root_pow _), add_mul]
  refine (norm_add_le _ _).trans (add_le_add (leading_bound hne hs.le hK hz s p) ?_)
  rw [norm_smul, norm_root_zpow, Int.cast_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right hr.le (Real.rpow_nonneg (norm_nonneg _) _)

/-- Expansions are required solely at simple collisions. -/
def RamifiedPairs (s : Fin n → Bool) (u : (Fin n → ℂ) → ℝ) : Prop :=
  ∀ p ∈ pairs n, ∀ y : Fin n → ℂ, y p.1 = y p.2 →
    (∀ q ∈ pairs n, y q.1 = y q.2 → q = p) → RamifiedAt s u p y

theorem RamifiedPairs.pairBounds (h : RamifiedPairs s u) : PairBounds s u :=
  fun p hp y hy hu ↦ (h p hp y hy hu).bound hp hy

/-- Conditional reconstruction from local dilation and pair expansions with cancellation
of just the leading coefficient on the diagonal. -/
theorem correlations_unique_of_ramification (F G : Correlations) (base : ∀ k ≤ 2, Agree F G k)
    (channels : ∀ k > 2, (∀ j < k, Agree F G j) → ∀ s : Fin k → Bool,
      ∃ A : ChiralAtlas (fun y ↦ F k s y - G k s y),
        A.Dilation (-(k : ℝ) / 15) ∧ RamifiedPairs s A.length) :
    ∀ k, Agree F G k := by
  apply correlations_unique_of_dilation F G base
  intro k hk ih s
  obtain ⟨A, hd, hp⟩ := channels k hk ih s
  exact ⟨A, hd, hp.pairBounds⟩

end StatMech.ThreeState
