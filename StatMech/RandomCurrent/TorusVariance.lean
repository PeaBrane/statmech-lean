module

public import StatMech.RandomCurrent.TorusCalc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Gaussian domination gives the variance estimate needed in ADCS §3.3. We use
the shifted partition function at both signs of a test field. The quadratic lower
bound on their sum avoids differentiating a finite-volume Gibbs expectation. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace StatMech.RandomCurrent.Torus
open Box

private theorem exp_pair_lower (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with hx | hx
    · exact pow_le_pow_left₀ hx (Real.self_le_sinh_iff.mpr hx) _
    · simpa only [Real.sinh_neg, neg_sq] using
        pow_le_pow_left₀ (neg_nonneg.mpr hx) (Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)) 2
  have hdouble := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_sq, Real.cosh_eq] at hdouble
  linarith

private theorem tilt_pair_lower (t x K : ℝ) :
    2 + t ^ 2 * ((1 - t ^ 2 * K / 2) * x ^ 2 - K) ≤
      Real.exp (t * x - t ^ 2 * K / 2) + Real.exp (-t * x - (-t) ^ 2 * K / 2) := by
  calc
    _ = (- (t ^ 2 * K / 2) + 1) * (2 + (t * x) ^ 2) := by ring
    _ ≤ Real.exp (-(t ^ 2 * K / 2)) * (Real.exp (t * x) + Real.exp (-(t * x))) :=
      mul_le_mul (Real.add_one_le_exp _) (exp_pair_lower _)
        (add_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add, neg_mul, neg_sq,
        add_comm _ (t * x), add_comm _ (-(t * x)), sub_eq_add_neg, sub_eq_add_neg]

/-- An unnormalized finite moment generating function bound controls the second moment. -/
theorem secondMoment_le_of_tilt {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (K : ℝ)
    (h : ∀ t : ℝ, ∑ σ, Real.exp (t * X σ - t ^ 2 * K / 2) * w σ ≤ ∑ σ, w σ) :
    ∑ σ, X σ ^ 2 * w σ ≤ K * ∑ σ, w σ := by
  let M := ∑ σ, X σ ^ 2 * w σ
  have ht : Tendsto (fun t : ℝ ↦ (1 - t ^ 2 * K / 2) * M) (𝓝[≠] 0) (𝓝 M) := by
    have hc : Continuous (fun t : ℝ ↦ (1 - t ^ 2 * K / 2) * M) := by fun_prop
    simpa using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ 0 := ht'
  have hl := sum_le_sum (s := univ) fun σ _ ↦
    mul_le_mul_of_nonneg_right (tilt_pair_lower t (X σ) K) (hw σ)
  simp only [add_mul, sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hl
  have hu := hl.trans (add_le_add (h t) (h (-t)))
  rw [← two_mul] at hu
  apply sub_nonpos.mp
  refine nonpos_of_mul_nonpos_right ?_ (sq_pos_of_ne_zero ht0)
  apply le_of_add_le_add_left (a := 2 * ∑ σ, w σ)
  rw [add_zero, sub_mul]
  exact hu

variable {N : ℕ} [NeZero N]

private theorem shift_energy (β t : ℝ) (u : Vertex N → ℝ) (σ : Vertex N → Bit) :
    Real.exp (-(β / 2) * edgeEnergy (fun x ↦ spin (σ x) - t * u x)) =
      Real.exp (-(β * Fintype.card (Edge N))) *
      (Real.exp (t * (β * ∑ e : Edge N, (spin (σ e.2) - spin (σ (nextV e.1 e.2))) *
        (u e.2 - u (nextV e.1 e.2))) - t ^ 2 * (β * edgeEnergy u) / 2) *
        spinWeight (net N) (coupling N β) σ) := by
  rw [spinWeight, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hconst : -(β * Fintype.card (Edge N)) = ∑ _ : Edge N, -β := by simp [mul_comm]
  rw [hconst]
  unfold edgeEnergy
  simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [net, coupling]
  have ha : spin (σ e.2) ^ 2 = 1 := by rw [sq, spin_mul_self]
  have hb : spin (σ (nextV e.1 e.2)) ^ 2 = 1 := by rw [sq, spin_mul_self]
  linear_combination -(β / 2) * ha - (β / 2) * hb

private theorem tilt_le {β : ℝ} (hg : Gaussian N β) (u : Vertex N → ℝ) (t : ℝ) :
    (∑ σ, Real.exp (t * (β * ∑ e : Edge N, (spin (σ e.2) - spin (σ (nextV e.1 e.2))) *
      (u e.2 - u (nextV e.1 e.2))) - t ^ 2 * (β * edgeEnergy u) / 2) *
      spinWeight (net N) (coupling N β) σ) ≤
        ∑ σ, spinWeight (net N) (coupling N β) σ := by
  have h := hg (fun x ↦ t * u x)
  have hz : (0 : Vertex N → ℝ) = fun x ↦ 0 * u x := by ext; simp
  rw [hz] at h
  simp only [shifted, shift_energy, ← mul_sum] at h
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, Real.exp_zero,
    one_mul] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos _)

/-- The variance of a Laplacian test is bounded by its potential's Dirichlet energy
times the inverse coupling. The constant mode drops out of both sides. -/
theorem form_lap_le {β : ℝ} (hβ : 0 < β) (hg : Gaussian N β) (u : Vertex N → ℝ) :
    form β (lap u) ≤ (1 / β) * ∑ x, u x * lap u x := by
  let X (σ : Vertex N → Bit) := β * ∑ x, spin (σ x) * lap u x
  let w := spinWeight (net N) (coupling N β)
  have htilt (t : ℝ) : (∑ σ, Real.exp (t * X σ - t ^ 2 * (β * edgeEnergy u) / 2) *
      w σ) ≤ ∑ σ, w σ := by
    have ht := tilt_le hg u t
    refine le_trans (le_of_eq ?_) ht
    refine sum_congr rfl fun σ _ ↦ ?_
    unfold X
    rw [← summation_by_parts (fun x ↦ spin (σ x)) u]
  have h := secondMoment_le_of_tilt w X (fun _ ↦ (Real.exp_pos _).le) _ htilt
  simp only [X, mul_pow, mul_assoc, ← mul_sum, edgeEnergy_eq] at h
  rw [form_eq_spin, div_le_iff₀ (spinPartition_pos _ _)]
  apply le_of_mul_le_mul_left _ (pow_pos hβ 2)
  apply h.trans_eq
  unfold w
  field_simp

end StatMech.RandomCurrent.Torus
