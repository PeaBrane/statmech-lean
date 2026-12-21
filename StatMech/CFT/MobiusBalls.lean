module

public import StatMech.CFT.MobiusForms
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Distortion of small balls under a Möbius transformation -/

@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.Mobius

/-- Away from the pole, sufficiently small balls avoid the pole and their images are
sandwiched between concentric balls with the first-order radii up to relative error `ε`. -/
theorem eventually_ball_sandwich (m : Mobius) {z : ℂ} (hd : m.denom z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ w ∈ Metric.ball z ρ, m.denom w ≠ 0) ∧
      Metric.ball (m.apply z) ((1 - ε) * m.jac z * ρ) ⊆ m.apply '' Metric.ball z ρ ∧
      m.apply '' Metric.ball z ρ ⊆ Metric.ball (m.apply z) ((1 + ε) * m.jac z * ρ) := by
  -- This factor extends the distance ratio continuously to the centre.
  let K (w : ℂ) := ‖m.a * m.d - m.b * m.c‖ / (‖m.denom w‖ * ‖m.denom z‖)
  have hdist {w : ℂ} (hw : m.denom w ≠ 0) :
      dist (m.apply w) (m.apply z) = K w * dist w z := by
    rw [dist_eq_norm, m.sub_apply hw hd, norm_div, norm_mul, norm_mul, dist_eq_norm]
    exact (div_mul_eq_mul_div _ _ _).symm
  have hc : ContinuousAt m.denom z := by unfold denom; fun_prop
  have hK : Tendsto K (𝓝 z) (𝓝 (m.jac z)) := by
    rw [jac, sq]
    exact tendsto_const_nhds.div (hc.norm.tendsto.mul_const _)
      (mul_ne_zero (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr hd))
  let U := {w | m.denom w ≠ 0 ∧ (1 - ε) * m.jac z < K w ∧ K w < (1 + ε) * m.jac z}
  have hj := m.jac_pos hd
  have hU : U ∈ 𝓝 z :=
    inter_mem (hc.eventually_ne hd) (hK (Ioo_mem_nhds
      (mul_lt_of_lt_one_left hj (sub_lt_self _ hε))
      (lt_mul_of_one_lt_left hj (lt_add_of_pos_right _ hε))))
  -- Local openness supplies a preimage in the fixed neighbourhood of controlled distortion.
  have him : m.apply '' U ∈ 𝓝 (m.apply z) := by
    have ha : AnalyticAt ℂ m.apply z := by
      unfold apply denom
      fun_prop (disch := exact hd)
    have hn : deriv m.apply z ≠ 0 := norm_pos_iff.mp ((m.jac_eq_norm_deriv hd) ▸ hj)
    rw [← ha.hasStrictDerivAt.map_nhds_eq hn]
    exact image_mem_map hU
  have h0 : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun ρ ↦ (1 - ε) * m.jac z * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.const_mul ((1 - ε) * m.jac z)
  filter_upwards [h0.eventually (eventually_ball_subset hU),
    hs.eventually (eventually_ball_subset him)] with ρ hρ hsub
  refine ⟨fun _ hw ↦ (hρ hw).1, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := hsub hy
    refine ⟨w, Metric.mem_ball.mpr ?_, rfl⟩
    rw [Metric.mem_ball, hdist hw.1] at hy
    exact lt_of_mul_lt_mul_left
      ((mul_le_mul_of_nonneg_right hw.2.1.le dist_nonneg).trans_lt hy)
      (mul_pos (sub_pos.mpr hε₁) hj).le
  · rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, hdist (hρ hw).1]
    exact (mul_le_mul_of_nonneg_right (hρ hw).2.2.le dist_nonneg).trans_lt
      (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hw) (mul_pos (add_pos one_pos hε) hj))

end StatMech.ThreeState.Mobius
