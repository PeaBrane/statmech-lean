module

public import StatMech.CFT.SpinRadial

/-!
# The simple charged floor

The vacuum lies below the charged floor, so the global lower bound in
`Spectrum.strong` is unavailable. A scaled limit on a single vector already identifies
its lowest possible spectral projection, by cutting off just above the exponent.
-/
public section
open Filter Topology
open scoped InnerProductSpace

namespace StatMech.RadialGap.Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : Spectrum H) {a : ℝ} {x y : H}

/-- Convergence at scale `a` excludes every energy below `a` on this vector. -/
theorem above_of_scaled_tendsto
    (h : Tendsto (fun r ↦ S.scaled a r x) (𝓝[>] (0 : ℝ)) (𝓝 y)) : S.Above a x := by
  have ht : Tendsto (fun r ↦ (⟪x, S.scaled a r x⟫_ℂ).re) (𝓝[>] (0 : ℝ))
      (𝓝 (⟪x, y⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner h)
  refine S.above_of_decay ⟨(⟪x, y⟫_ℂ).re + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually
    (gt_mem_nhds (lt_add_one (⟪x, y⟫_ℂ).re))] with r hr hh
  change 0 < r at hr
  change (⟪x, S.scaled a r x⟫_ℂ).re < _ at hh
  rw [scaled, smul_apply, inner_smul_right, Complex.re_ofReal_mul, Real.rpow_neg hr.le,
    ← div_eq_inv_mul, div_lt_iff₀ (Real.rpow_pos_of_pos hr _)] at hh
  exact hh.le

/-- The scaled limit equals the energy cutoff, without a bound on any other vector. -/
theorem projection_of_scaled_tendsto
    (h : Tendsto (fun r ↦ S.scaled a r x) (𝓝[>] (0 : ℝ)) (𝓝 y)) : S.P a x = y := by
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))
  have ha : Tendsto (fun r ↦ S.scaled a r (S.P a x)) (𝓝[>] (0 : ℝ)) (𝓝 (S.P a x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [small] with r hr
    exact (S.scaled_fixed (S.atom a x (S.above_of_scaled_tendsto h) r hr.1 hr.2) hr.1).symm
  suffices ‖y - S.P a x‖ ≤ 0 from (sub_eq_zero.mp (norm_le_zero_iff.mp this)).symm
  have hc := ((S.right a x).sub_const (S.P a x)).norm
  rw [sub_self, norm_zero] at hc
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have ht : Tendsto (fun r ↦ S.scaled a r (x - S.P b x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ ↦ r ^ (b - a) * ‖x - S.P b x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id.rpow_const_nhds_zero (sub_pos.mpr (show a < b from hb)))).mul_const
          ‖x - S.P b x‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hl)
    filter_upwards [small] with r hr
    exact S.scaled_tail hr.1 hr.2 a b x
  have hd : Tendsto (fun r ↦ S.scaled a r (S.P b x - S.P a x)) (𝓝[>] (0 : ℝ))
      (𝓝 (y - S.P a x)) := by
    simpa only [map_sub, sub_sub_cancel, sub_zero] using (h.sub ht).sub ha
  refine le_of_tendsto hd.norm ?_
  filter_upwards [small] with r hr
  simpa only [sub_self, Real.rpow_zero, one_mul] using
    S.scaled_le (S.above_of_scaled_tendsto hd) hr.1 hr.2 a

end StatMech.RadialGap.Spectrum

namespace StatMech.ThreeState.SquareBox.ArmInput
open OS

variable (I : ArmInput) (a : Bool) {η : ℝ} (hη : 0 < η)
variable (hc : ChargedCross I I.reflectedSpace a η) (v : I.reflectedSpace.H)
variable (hv : v ∈ sector I I.reflectedSpace (clock a))
include hη hc hv

/-- The charged scaling limit on the entire closed sector. -/
theorem charged_limit :
    Tendsto (fun r ↦ I.radial.S.scaled (2/15) r v) (𝓝[>] (0 : ℝ))
      (𝓝 (⟪originSpin I I.reflectedSpace a, v⟫_ℂ • originSpin I I.reflectedSpace a)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ℝ ↦ r ^ η * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.rpow_const_nhds_zero hη)).mul_const ‖v‖
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hr'
  rw [dist_eq_norm]
  exact I.charged_estimate a hc r hr hr' v hv

/-- The energy of every charged state is supported in `[2/15, ∞)`. -/
theorem charged_above : I.radial.S.Above (2/15) v :=
  I.radial.S.above_of_scaled_tendsto (I.charged_limit a hη hc v hv)

/-- At the floor the charged spectral projection is exactly the origin spin projection. -/
theorem charged_projection :
    I.radial.S.P (2/15) v =
      ⟪originSpin I I.reflectedSpace a, v⟫_ℂ • originSpin I I.reflectedSpace a :=
  I.radial.S.projection_of_scaled_tendsto (I.charged_limit a hη hc v hv)

/-- Removing the floor leaves spectral support at or above `2/15 + η`. -/
theorem charged_remainder_above :
    I.radial.S.Above (2/15 + η) (v - I.radial.S.P (2/15) v) := by
  let S := I.radial.S
  let w := v - S.P (2/15) v
  refine S.above_of_decay ⟨‖w‖ * ‖v‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hr'
  change 0 < r at hr
  have hs : ‖S.scaled (2/15) r w‖ ≤ r ^ η * ‖v‖ := by
    have he := S.atom _ v (I.charged_above a hη hc v hv) r hr hr'
    rw [show w = v - S.P (2/15) v from rfl, map_sub, S.scaled_fixed he hr,
      show S.P (2/15) v = _ from I.charged_projection a hη hc v hv]
    exact I.charged_estimate a hc r hr hr' v hv
  rw [RadialGap.Spectrum.scaled, smul_apply, norm_smul,
    Complex.norm_of_nonneg (Real.rpow_nonneg hr.le _), Real.rpow_neg hr.le,
    ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hr _)] at hs
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm w (S.D r w)).trans ?_)
  rw [Real.rpow_add hr]
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg w)).trans_eq (by ac_rfl)

/-- Every cutoff between the floor and the next possible energy gives the same line. -/
theorem charged_projection_in_gap {b : ℝ} (hb : 2/15 ≤ b) (hb' : b < 2/15 + η) :
    I.radial.S.P b v =
      ⟪originSpin I I.reflectedSpace a, v⟫_ℂ • originSpin I I.reflectedSpace a := by
  have h := I.charged_remainder_above a hη hc v hv b hb'
  rwa [map_sub, I.radial.S.nested _ _ hb, sub_eq_zero, I.charged_projection a hη hc v hv] at h

/-- Any charged state of dimension `2/15` lies on the origin spin line. -/
theorem charged_unique (he : ∀ r : ℝ, 0 < r → r < 1 →
    I.radial.S.D r v = (↑(r ^ (2/15 : ℝ) : ℝ) : ℂ) • v) :
    v = ⟪originSpin I I.reflectedSpace a, v⟫_ℂ • originSpin I I.reflectedSpace a := by
  refine tendsto_nhds_unique ?_ (I.charged_limit a hη hc v hv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hr'
  exact (I.radial.S.scaled_fixed (he r hr hr') hr).symm

omit hv in
/-- The cutoff restricted to this sector has rank one, witnessed by the unit origin spin. -/
theorem charged_rank :
    Module.finrank ℂ ((sector I I.reflectedSpace (clock a)).map
      (I.radial.S.P (2/15)).toLinearMap) = 1 := by
  let u := originSpin I I.reflectedSpace a
  have hu : u ∈ sector I I.reflectedSpace (clock a) := by
    simpa [u, originSpin] using diskVec_mem_sector I I.reflectedSpace (fun _ ↦ a) originSite
  have hn : ‖u‖ = 1 := (I.origin a).1
  have he : (sector I I.reflectedSpace (clock a)).map (I.radial.S.P (2/15)).toLinearMap =
      Submodule.span ℂ {u} := by
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (I.charged_projection a hη hc w hw).symm⟩
    refine (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u, hu, ?_⟩
    change I.radial.S.P (2/15) u = u
    rw [I.charged_projection a hη hc u hu, inner_self_eq_one_of_norm_eq_one hn, one_smul]
  rw [he]
  exact finrank_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))

end StatMech.ThreeState.SquareBox.ArmInput
