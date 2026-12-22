module

public import StatMech.CMR.OrderImbalance.Torus

/-!
# Overlap order forces a density imbalance between the two signs of blue clusters

The model is the fair ±1 Edwards–Anderson model with zero field on periodic tori, with two
independent replicas at the same disorder and the blue bonds of the CMR representation. In every
periodic limit, for every dimension `d ≥ 1` and every finite `β > 0`, the spatial average `Q` of
the overlap and the difference `D` of the densities of positive and negative infinite blue
clusters satisfy `E[Q D] ≥ coth (2 d β) E[Q²]` and `E[D²] ≥ coth (2 d β) ^ 2 E[Q²]`.

These are statements about spatial averages of the ensemble. They compare two second moments and
do not show overlap order at any temperature.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
namespace StatMech.CMR.OrderImbalance
open Canonical Torus

variable {d : ℕ} {β : ℝ} {μ : ProbabilityMeasure (Config (Fin d → ℤ))}

/-- The periodic tori give an instance of the abstract comparison data, with the same `Q` and
`D` and with the constant incident strength `2 d β`. -/
theorem exists_periodic (h : PeriodicLimit d β μ) (hd : 0 < d) :
    ∃ (ν : ℕ → ProbabilityMeasure (Config (Fin d → ℤ))) (P : Periodic (Fin d → ℤ) ν μ),
      P.selection.limit.Q = Q μ ∧ P.selection.limit.D =ᵐ[(μ : Measure _)] D μ ∧
        P.g = fun _ ↦ 2 * d * β := by
  obtain ⟨hβ, N, hN, hμ⟩ := h
  exact ⟨_, periodic hβ N hN hd hμ, rfl, periodic_D hβ N hN hd hμ, rfl⟩

/-- Main result. Take the fair ±1 Edwards–Anderson model with zero field on periodic tori in any
dimension `d ≥ 1`, at any finite inverse temperature `β > 0`, and any subsequential local limit
of the overlaps and blue bonds of two independent replicas. Then
`E[Q D] ≥ coth (2 d β) E[Q²]` and `E[D²] ≥ coth (2 d β) ^ 2 E[Q²]`, where `Q` is the spatial
average of the overlap and `D` is the difference of the densities of positive and negative
infinite blue clusters. This is a statement about spatial averages of the ensemble. It does not
show overlap order, that is `E[Q²] > 0`, at any temperature. -/
theorem order_imbalance (h : PeriodicLimit d β μ) (hd : 0 < d) (hβ : 0 < β) :
    (Real.tanh (2 * d * β))⁻¹ * ∫ ω, Q μ ω ^ 2 ∂μ ≤ ∫ ω, Q μ ω * D μ ω ∂μ ∧
      (Real.tanh (2 * d * β))⁻¹ ^ 2 * ∫ ω, Q μ ω ^ 2 ∂μ ≤ ∫ ω, D μ ω ^ 2 ∂μ := by
  obtain ⟨ν, P, hQ, hD, hg⟩ := exists_periodic h hd
  obtain ⟨h1, h2⟩ := P.selection.bounded_moments (M := 2 * d * β) (by positivity)
    (.of_forall fun ω ↦ (congrFun hg ω).le)
  have hq : P.selection.limit.q2 = ∫ ω, Q μ ω ^ 2 ∂μ := by rw [Limit.q2, hQ]
  have hqd : P.selection.limit.qd = ∫ ω, Q μ ω * D μ ω ∂μ := by
    rw [Limit.qd, hQ]
    exact integral_congr_ae (hD.mono fun ω hω ↦ congrArg (Q μ ω * ·) hω)
  have hdd : P.selection.limit.d2 = ∫ ω, D μ ω ^ 2 ∂μ :=
    integral_congr_ae (hD.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  rw [hq] at h1 h2
  exact ⟨h1.trans_eq hqd, h2.trans_eq hdd⟩

/-- If the overlap has order then the two signs of blue clusters have different densities with
positive probability, and the second moment of the difference is strictly larger than that of
the overlap. The hypothesis `0 < E[Q²]` is not proved here at any temperature. -/
theorem imbalance_pos (h : PeriodicLimit d β μ) (hd : 0 < d) (hβ : 0 < β)
    (hq : 0 < ∫ ω, Q μ ω ^ 2 ∂μ) :
    ∫ ω, Q μ ω ^ 2 ∂μ < ∫ ω, D μ ω ^ 2 ∂μ ∧
      0 < (μ : Measure (Config (Fin d → ℤ))) {ω | density μ false ω ≠ density μ true ω} := by
  have hM : (0 : ℝ) < 2 * d * β := by positivity
  have hc : 1 < (Real.tanh (2 * d * β))⁻¹ ^ 2 := by
    rw [Limit.inv_tanh_eq hM]
    exact one_lt_pow₀ (lt_add_of_pos_right 1 (Limit.gamma_pos hM)) two_ne_zero
  have hlt := (lt_mul_of_one_lt_left hq hc).trans_le (order_imbalance h hd hβ).2
  refine ⟨hlt, pos_iff_ne_zero.mpr fun h0 ↦ (hq.trans hlt).ne' ?_⟩
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω
  have he : density μ false ω = density μ true ω := not_not.mp hω
  simp [D, he]

/-- The same inequalities for any mean-square limits `q'` and `d'` of the two cube averages,
without conditional expectations in the statement. It concerns spatial averages of the ensemble
and does not show overlap order at any temperature. -/
theorem order_imbalance_of_tendsto (h : PeriodicLimit d β μ) (hd : 0 < d) (hβ : 0 < β)
    {q' d' : Config (Fin d → ℤ) → ℝ}
    (tq : Tendsto (fun n ↦ eLpNorm (fun ω ↦ spatialMean site (Cubic.box d n) ω - q' ω) 2
      (μ : Measure (Config (Fin d → ℤ)))) atTop (𝓝 0))
    (td : Tendsto (fun n ↦ eLpNorm (fun ω ↦
      (spatialMean (fun x ↦ (blueSet false x).indicator fun _ ↦ (1 : ℝ)) (Cubic.box d n) ω -
        spatialMean (fun x ↦ (blueSet true x).indicator fun _ ↦ (1 : ℝ)) (Cubic.box d n) ω) -
          d' ω) 2 (μ : Measure (Config (Fin d → ℤ)))) atTop (𝓝 0)) :
    (Real.tanh (2 * d * β))⁻¹ * ∫ ω, q' ω ^ 2 ∂μ ≤ ∫ ω, q' ω * d' ω ∂μ ∧
      (Real.tanh (2 * d * β))⁻¹ ^ 2 * ∫ ω, q' ω ^ 2 ∂μ ≤ ∫ ω, d' ω ^ 2 ∂μ := by
  have hq : Q μ =ᵐ[(μ : Measure _)] q' := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (tendsto_Q h))
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero tq)
  have ts := (tendsto_density h false).add (tendsto_density h true)
  rw [add_zero] at ts
  have tD := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ts
    (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_sub_le one_le_two)
  have hd' : D μ =ᵐ[(μ : Measure _)] d' := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (tD.congr fun n ↦ congrArg
      (eLpNorm · 2 (μ : Measure (Config (Fin d → ℤ)))) (sub_sub_sub_comm _ _ _ _)))
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero td)
  have h2 : ∫ ω, Q μ ω ^ 2 ∂μ = ∫ ω, q' ω ^ 2 ∂μ :=
    integral_congr_ae (hq.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  have h3 : ∫ ω, D μ ω ^ 2 ∂μ = ∫ ω, d' ω ^ 2 ∂μ :=
    integral_congr_ae (hd'.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  have h4 : ∫ ω, Q μ ω * D μ ω ∂μ = ∫ ω, q' ω * d' ω ∂μ :=
    integral_congr_ae (by filter_upwards [hq, hd'] with ω h1 h2 using by rw [h1, h2])
  have hm := order_imbalance h hd hβ
  rwa [h2, h3, h4] at hm

end StatMech.CMR.OrderImbalance
