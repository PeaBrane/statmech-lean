module

public import StatMech.Analysis.Punctured

/-! Divisor bounds for locally supported profiles along a complex line. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech

variable {I : Type*} {u : ℂ → ℝ} {z : ℂ}

/-- Multiply a supported profile by the norm of a local holomorphic factor. -/
theorem SupportedAt.mul_norm (h : SupportedAt u z) {g : ℂ → ℂ}
    (hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) :
    SupportedAt (fun w ↦ u w * ‖g w‖) z := by
  obtain ⟨hc, f, he, hd, hl⟩ := h
  refine ⟨hc.mul hg.self_of_nhds.continuousAt.norm, fun w ↦ f w * g w, ?_, ?_, ?_⟩
  · rw [norm_mul, he]
  · filter_upwards [hd, hg] with w hw hw'
    exact hw.mul hw'
  · filter_upwards [hl] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

variable (s : Finset I) (a : I → ℂ) (e : I → ℤ)

private theorem divisor_differentiable (hz : z ∉ s.image a) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, (w - a i) ^ e i) z := by
  apply DifferentiableAt.fun_finsetProd (f := fun i w ↦ (w - a i) ^ e i)
  intro i hi
  have hne : z ≠ a i := fun h ↦ hz (mem_image.mpr ⟨i, hi, h.symm⟩)
  exact (differentiableAt_id.sub_const (a i)).zpow (Or.inl (sub_ne_zero.mpr hne))

theorem SupportedAt.mul_divisor (h : SupportedAt u z) (hz : z ∉ s.image a) :
    SupportedAt (fun w ↦ u w * ∏ i ∈ s, ‖w - a i‖ ^ e i) z := by
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun y ↦ ∏ i ∈ s, (y - a i) ^ e i) w := by
    filter_upwards [(s.image a).finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact divisor_differentiable s a e hw
  simpa only [norm_prod, norm_zpow] using h.mul_norm hd

/-- At infinity the norm of the divisor factor is asymptotic to a single radial power. -/
theorem divisor_norm_tendsto :
    Tendsto (fun z : ℂ ↦ (∏ i ∈ s, ‖z - a i‖ ^ e i) / ‖z‖ ^ (∑ i ∈ s, (e i : ℝ)))
      (cocompact ℂ) (𝓝 1) := by
  have hi : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h (i : I) : Tendsto (fun z : ℂ ↦ ‖1 - a i / z‖ ^ e i) (cocompact ℂ) (𝓝 1) := by
    have h₁ : Tendsto (fun z : ℂ ↦ ‖1 - a i / z‖) (cocompact ℂ) (𝓝 1) := by
      simpa [div_eq_mul_inv] using ((hi.const_mul (a i)).const_sub 1).norm
    simpa using h₁.zpow₀ (e i) (Or.inl one_ne_zero)
  have ht : Tendsto (fun z : ℂ ↦ ∏ i ∈ s, ‖1 - a i / z‖ ^ e i) (cocompact ℂ) (𝓝 1) := by
    simpa using tendsto_finsetProd (f := fun i (z : ℂ) ↦ ‖1 - a i / z‖ ^ e i)
      (a := fun _ ↦ 1) s (fun i _ ↦ h i)
  apply ht.congr'
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop 0)]
    with z hz
  simp only [one_sub_div (norm_pos_iff.mp hz), norm_div, div_zpow, prod_div_distrib,
    Real.rpow_sum_of_pos hz, Real.rpow_intCast]

private theorem divisor_local_bound (ha : Set.InjOn a ↑s) (hu : ∀ w, 0 ≤ u w)
    {i : I} (hi : i ∈ s) {M : ℝ} (hb : ∀ᶠ w in 𝓝 (a i), u w * ‖w - a i‖ ^ e i ≤ M) :
    ∃ L : ℝ, ∀ᶠ w in 𝓝 (a i), u w * ∏ j ∈ s, ‖w - a j‖ ^ e j ≤ L := by
  classical
  -- After removing the marked factor, the remaining product is regular at a i.
  let g := fun w : ℂ ↦ ∏ j ∈ s.erase i, (w - a j) ^ e j
  have hne : a i ∉ (s.erase i).image a := by
    intro h
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact ha.ne hj hi hne he
  have hc : ContinuousAt (fun w ↦ ‖g w‖) (a i) :=
    (divisor_differentiable (s.erase i) a e hne).continuousAt.norm
  refine ⟨M * (‖g (a i)‖ + 1), ?_⟩
  filter_upwards [hb, hc.eventually (gt_mem_nhds (lt_add_one ‖g (a i)‖))] with w hw hw'
  rw [← mul_prod_erase s (fun j ↦ ‖w - a j‖ ^ e j) hi, ← mul_assoc]
  have hM := (mul_nonneg (hu w) (zpow_nonneg (norm_nonneg _) _)).trans hw
  have h := mul_le_mul hw hw'.le (norm_nonneg (g w)) hM
  simpa only [g, norm_prod, norm_zpow] using h

private theorem divisor_growth (hu : ∀ w, 0 ≤ u w) {K d : ℝ}
    (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) :
    ∀ᶠ w in cocompact ℂ,
      u w * ∏ i ∈ s, ‖w - a i‖ ^ e i ≤ K * 2 * ‖w‖ ^ (d + ∑ i ∈ s, (e i : ℝ)) := by
  have ht := divisor_norm_tendsto s a e
  filter_upwards [hg, ht.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop 0)] with w hw hb hp
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hb.le
  rw [Real.rpow_add hp, mul_mul_mul_comm K]
  exact mul_le_mul hw h (prod_nonneg fun i _ ↦ zpow_nonneg (norm_nonneg _) _)
    ((hu w).trans hw)

/-- Local bounds after clearing signed orders at distinct points constrain the growth exponent
at infinity. Positive orders allow poles, while negative orders impose zeros. -/
theorem divisor_exponent_nonneg (ha : Set.InjOn a ↑s) (hu : ∀ w, 0 ≤ u w)
    (hs : ∀ w ∉ s.image a, SupportedAt u w)
    (hb : ∀ i ∈ s, ∃ M : ℝ, ∀ᶠ w in 𝓝 (a i), u w * ‖w - a i‖ ^ e i ≤ M)
    (hne : ∃ w ∉ s.image a, 0 < u w) {K d : ℝ}
    (hg : ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ d) : 0 ≤ d + ∑ i ∈ s, (e i : ℝ) := by
  refine punctured_exponent_nonneg (s.image a)
    (u := fun w ↦ u w * ∏ i ∈ s, ‖w - a i‖ ^ e i) ?_ ?_ ?_ ?_ (divisor_growth s a e hu hg)
  · exact fun w ↦ mul_nonneg (hu w) (prod_nonneg fun _ _ ↦ zpow_nonneg (norm_nonneg _) _)
  · exact fun w hw ↦ (hs w hw).mul_divisor s a e hw
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨M, hM⟩ := hb i hi
    exact divisor_local_bound s a e ha hu hi hM
  obtain ⟨w, hw, hp⟩ := hne
  refine ⟨w, hw, mul_pos hp (prod_pos fun i hi ↦ zpow_pos (norm_pos_iff.mpr ?_) _)⟩
  exact sub_ne_zero.mpr fun h ↦ hw (mem_image.mpr ⟨i, hi, h.symm⟩)

end StatMech
