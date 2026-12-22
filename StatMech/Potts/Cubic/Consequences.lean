module

public import StatMech.Potts.Cubic.Defs
public import StatMech.Potts.TwoPoint
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Consequences of a discontinuous transition

The wired connection probability is the normalized magnetization at the center of a cube whose
faces are wired. A discontinuous transition in the sense of `Discontinuous` makes the order
parameter discontinuous and the pressure non-differentiable at the threshold, and bounds the
mean free cluster size there uniformly in the cube.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

variable {d q : ℕ} [NeZero q]

/-- The probability that two vertices share a color in the Potts law, rescaled to be zero for
independent colors and one for equal colors. -/
def agreement {V E : Type*} [Fintype V] [Fintype E] (G : Network V E) (q : ℕ) [NeZero q] (β : ℝ)
    (x y : V) : ℝ :=
  ((q : ℝ) * (G.potts (fun _ ↦ act β) (fun _ ↦ act_nonneg β) (Fin q)).expect
      (fun σ ↦ if σ x = σ y then (1 : ℝ) else 0) - 1) / (q - 1)

/-- The wired arm is the normalized magnetization at the center of a cube with wired faces. -/
theorem wiredArm_eq_agreement (hq : 2 ≤ q) (β : ℝ) (l : ℕ) :
    wiredArm d q β l = agreement (wiredNet d l) q β (collapse d l 0) none := by
  have h := (wiredNet d l).spin_pair (Fin q) (fun _ ↦ act β) (fun _ ↦ act_nonneg β)
    (collapse d l 0) none
  simp only [Fintype.card_fin] at h
  have h1 : (q : ℝ) ≠ 0 := by positivity
  have h2 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h3 : wiredArm d q β l = ((wiredNet d l).fk (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q
      (Nat.cast_pos.mpr (NeZero.pos q))).expect
        fun A ↦ if (wiredNet d l).Linked A (collapse d l 0) none then (1 : ℝ) else 0 := rfl
  unfold agreement
  rw [eq_comm, div_eq_iff h2]
  refine Eq.trans (congrArg (fun z ↦ (q : ℝ) * z - 1) (Eq.trans ?_ h)) ?_
  · congr!
  · rw [h3]
    field_simp
    ring

private theorem arm_nonneg (β : ℝ) (l : ℕ) : 0 ≤ wiredArm d q β l := by
  unfold wiredArm Weight.expect
  refine smul_nonneg (inv_nonneg.mpr (Weight.total_pos _).le) (sum_nonneg fun A _ ↦ ?_)
  exact smul_nonneg ((wiredLaw d q β l).nonneg A) (by dsimp only; split_ifs <;> norm_num)

/-- There is no order below the threshold. -/
theorem order_eq_zero_of_lt {β : ℝ} (h0 : 0 ≤ β) (h : β < threshold d q) : order d q β = 0 :=
  le_antisymm (not_lt.mp fun hp ↦
    (csInf_le (s := {β | 0 ≤ β ∧ 0 < order d q β}) ⟨0, fun _ hx ↦ hx.1⟩ ⟨h0, hp⟩).not_gt h)
    (le_ciInf fun l ↦ arm_nonneg β l)

namespace Discontinuous

/-- The order parameter is discontinuous at the threshold. -/
theorem not_continuousAt (h : Discontinuous d q) :
    ¬ContinuousAt (order d q) (threshold d q) := by
  intro hc
  have h1 : Tendsto (order d q) (𝓝[<] threshold d q) (𝓝 (order d q (threshold d q))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (order d q) (𝓝[<] threshold d q) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h.onset] with β hβ
    exact (order_eq_zero_of_lt hβ.1.le hβ.2).symm
  have := tendsto_nhds_unique h1 h2
  linarith [h.jump]

/-- The pressure is not differentiable at the threshold. -/
theorem not_differentiableAt (h : Discontinuous d q) :
    ¬DifferentiableAt ℝ (pressure d q) (threshold d q) := by
  intro hd
  obtain ⟨a, b, hab, ha, hb⟩ := h.latent
  have h1 := (uniqueDiffWithinAt_Iic (threshold d q)).eq_deriv _ ha hd.hasDerivAt.hasDerivWithinAt
  have h2 := (uniqueDiffWithinAt_Ici (threshold d q)).eq_deriv _ hb hd.hasDerivAt.hasDerivWithinAt
  linarith

private theorem summable_exp {c : ℝ} (hc : 0 < c) :
    Summable fun z : ℤ ↦ Real.exp (-c * z.natAbs) := by
  have h : Summable fun n : ℕ ↦ Real.exp (-c * n) := by
    simpa [mul_comm, ← Real.exp_nat_mul] using
      summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith))
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

private theorem sum_box_le {c : ℝ} (hc : 0 < c) (l : ℕ) :
    ∑ y ∈ box d l, Real.exp (-c * norm1 y) ≤ (∑' z : ℤ, Real.exp (-c * z.natAbs)) ^ d := by
  have h : ∀ y : Site d, Real.exp (-c * norm1 y) = ∏ i, Real.exp (-c * (y i).natAbs) := fun y ↦ by
    rw [← Real.exp_sum, ← mul_sum, norm1, Nat.cast_sum]
  simp_rw [h, box]
  rw [← prod_univ_sum (fun _ ↦ Icc (-(l : ℤ)) l) fun _ z ↦ Real.exp (-c * z.natAbs)]
  refine (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun _ _ ↦
    (summable_exp hc).sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le).trans_eq ?_
  simp

/-- The mean free cluster size of the origin at the threshold is bounded uniformly in the cube. -/
theorem susceptibility (h : Discontinuous d q) : ∃ C : ℝ, ∀ l : ℕ,
    (freeLaw d q (threshold d q) l).expect (fun A ↦
      ∑ y, if (freeNet d l).Linked A ⟨0, zero_mem_box d l⟩ y then (1 : ℝ) else 0) ≤ C := by
  obtain ⟨C, c, hc, hC⟩ := h.decay
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ freeArm d q (threshold d q) 0 0 := by
      unfold freeArm Weight.expect
      refine smul_nonneg (inv_nonneg.mpr (Weight.total_pos _).le) (sum_nonneg fun A _ ↦ ?_)
      exact smul_nonneg ((freeLaw d q _ 0).nonneg A) (by dsimp only; split_ifs <;> norm_num)
    simpa using h0.trans (hC 0 0)
  refine ⟨C * (∑' z : ℤ, Real.exp (-c * z.natAbs)) ^ d, fun l ↦ ?_⟩
  have hsum : (freeLaw d q (threshold d q) l).expect (fun A ↦
      ∑ y, if (freeNet d l).Linked A ⟨0, zero_mem_box d l⟩ y then (1 : ℝ) else 0) =
      ∑ y, (freeLaw d q (threshold d q) l).expect fun A ↦
        if (freeNet d l).Linked A ⟨0, zero_mem_box d l⟩ y then (1 : ℝ) else 0 := by
    simp only [Weight.expect, smul_sum]
    rw [sum_comm]
  rw [hsum]
  calc _ ≤ ∑ y : box d l, C * Real.exp (-c * norm1 y.1) := sum_le_sum fun y _ ↦ by
        refine (Weight.expect_mono _ fun A ↦ ?_).trans (hC l (norm1 y.1))
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd ⟨y, le_rfl, h1⟩ h2
        · exact zero_le_one
        · exact le_rfl
    _ = C * ∑ y ∈ box d l, Real.exp (-c * norm1 y) := by
        rw [← mul_sum, ← sum_coe_sort (box d l)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_box_le hc l) hC0

end StatMech.Cubic.Discontinuous
