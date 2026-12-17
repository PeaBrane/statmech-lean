module

public import StatMech.CFT.Doublets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The crossing cube on the charged doublet

Evaluate the continued reflection identity at the reciprocal of a point just below
zero. Both charged arguments then lie in the original disk, where the first exchange
determines their relation.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.FourSpin
open Concrete Channel

private theorem inv_upper {z : ℂ} (hz : z.im < 0) : 0 < (1 / z).im := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [one_div, Complex.inv_im]
  exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hn)

private theorem mixed_cpow {a b : ℂ} (ha : 0 ≤ a.im) (hb : b.im < 0) (k : ℂ) :
    (a * b) ^ k = a ^ k * b ^ k := by
  apply Complex.mul_cpow
  constructor
  · exact lt_add_of_nonneg_of_lt (Complex.arg_nonneg_iff.mpr ha) (Complex.neg_pi_lt_arg b)
  · exact (add_le_of_nonpos_right (Complex.arg_neg_iff.mpr hb).le).trans (Complex.arg_le_pi a)

private theorem cube_scalar {z : ℂ} (hz : z.im < 0) :
    (1 - z) ^ (-2 / 15 : ℂ) * (1 / z) ^ (-2 / 15 : ℂ) =
      (1 - 1 / z) ^ (-2 / 15 : ℂ) * p * p * spinRotation 18 := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hu := inv_upper hz
  have hu' : (1 - 1 / z).im < 0 := by simpa using hu
  have he : 0 ≤ (1 / z - 1).im := by simpa using hu.le
  have hpow : z ^ (-2 / 15 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn)
  have hr : (-1 : ℂ) ^ (-2 / 15 : ℂ) = p * p * spinRotation 18 := by
    rw [p, ← spinRotation_add, ← spinRotation_add, spinRotation,
      Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    push_cast
    congr 1
    ring
  -- Factor twice with arguments of opposite signs to keep the principal powers.
  rw [show 1 - z = (1 / z - 1) * z by field_simp, mixed_cpow he hz,
    one_div z, Complex.inv_cpow _ _ (Complex.arg_lt_pi_iff.mpr (.inr hz.ne)).ne, mul_assoc,
    mul_inv_cancel₀ hpow, mul_one, ← one_div z,
    show 1 / z - 1 = (-1) * (1 - 1 / z) by ring,
    mixed_cpow (by simp) hu', hr]
  ring

/-- The continued reflection identity forces the charged block of the cube
on a lower half-disk. -/
theorem charged_cube (C : Connection) (X : ℂ → Doublet)
    (matchX : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < 1 → X z = chargedPair z)
    (cross : ∀ z : ℂ, 0 < z.im → z ^ (-2 / 15 : ℂ) • C.W.symm (X (1 / z)) =
      p • R (C.J (p • R ((1 - z) ^ (-2 / 15 : ℂ) • C.W.symm (X (1 / (1 - z)))))))
    (hcharge : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      (1 - z) ^ (-2 / 15 : ℂ) • chargedPair (flip z) = R (chargedPair z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      C.W (R (C.J (R (C.W.symm (R (chargedPair z)))))) = spinRotation 18 • chargedPair z := by
  have hf : ContinuousAt flip 0 := by unfold flip; fun_prop (disch := norm_num)
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖flip z‖ < 1 :=
    hf.norm.eventually (gt_mem_nhds (by simp [flip]))
  filter_upwards [hcharge, hsmall, Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hc hs hz
  intro hi
  have hn : z ≠ 0 := by rintro rfl; simp at hi
  have hu := inv_upper hi
  have ht : (1 - 1 / z).im < 0 := by simpa using hu
  have ht' : 1 - 1 / z ≠ 0 := fun h ↦ by rw [h] at ht; simp at ht
  have he : 1 / (1 - 1 / z) = flip z := by
    unfold flip
    rw [show 1 - 1 / z = (z - 1) / z by field_simp, one_div, inv_div]
  have hi' := inv_upper ht
  rw [he] at hi'
  have hx := cross (1 / z) hu
  rw [one_div_one_div, he, matchX z hi.ne (by simpa [Metric.mem_ball] using hz),
    matchX _ hi'.ne' hs] at hx
  have hy := congrArg (fun v ↦ C.W ((1 - z) ^ (-2 / 15 : ℂ) • v)) hx
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_smul] at hy
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  have ha : (1 - 1 / z) ^ (-2 / 15 : ℂ) * p * p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ht')) hp) hp
  apply smul_right_injective Doublet ha
  simp only [← hc hi, map_smul, smul_smul]
  rw [← cube_scalar hi, hy]
  congr 1
  ring

private theorem lower_lens {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 → P z) :
    ∃ z ∈ lens, ∀ᶠ w in 𝓝 z, P w := by
  let f : ℝ → ℂ := fun t ↦ ⟨t, -t⟩
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt f 0 := by simp only [f, Complex.mk_eq_add_mul_I]; fun_prop
    simpa [f, Complex.mk_eq_add_mul_I] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f t‖ < 1 :=
    hf.norm.eventually (gt_mem_nhds (by simp))
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ⟨ht₀, ht₁⟩, hsmall, hnear⟩ :=
    (ht.and (hb.and (hf.eventually h.eventually_nhds))).exists
  refine ⟨f t, ⟨hsmall, ?_⟩, ?_⟩
  · apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (1 - t) * (1 - t) + (0 - -t) * (0 - -t) < 1 ^ 2
    nlinarith [mul_lt_mul_of_pos_left ht₁ ht₀]
  · have hi : (f t).im < 0 := neg_neg_of_pos ht₀
    filter_upwards [hnear, Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hi)]
      with z hz him using hz him

private theorem row_vanishes
    (hind : ∀ a b : ℂ, (∀ z ∈ lens, a * chart parafermion z + b * chart spin z = 0) →
      a = 0 ∧ b = 0)
    (L : Doublet →ₗ[ℂ] ℂ)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 → L (chargedPair z) = 0) (x : Doublet) :
    L x = 0 := by
  have hrow (y : Doublet) : L y = L (1, 0) * y.1 + L (0, 1) * y.2 := by
    have hy : y = y.1 • ((1, 0) : Doublet) + y.2 • ((0, 1) : Doublet) := by ext <;> simp
    conv_lhs => rw [hy, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  obtain ⟨w, hw, he⟩ := lower_lens h
  have ha : AnalyticOnNhd ℂ
      (fun z ↦ L (1, 0) * chart parafermion z + L (0, 1) * chart spin z) lens := by
    intro z hz
    exact (analyticAt_const.fun_mul (analytic_chart _ hz.1 hz.2)).fun_add
      (analyticAt_const.fun_mul (analytic_chart _ hz.1 hz.2))
  obtain ⟨h₁, h₂⟩ := hind (L (1, 0)) (L (0, 1))
    (ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
      lens_connected hw (by
        filter_upwards [he] with z hz
        rw [hrow] at hz
        exact hz))
  rw [hrow, h₁, h₂, zero_mul, zero_mul, zero_add]

/-- Independence on the lens promotes the half-disk calculation to the whole doublet. -/
theorem charged_cube_of_independent (C : Connection)
    (hind : ∀ a b : ℂ, (∀ z ∈ lens, a * chart parafermion z + b * chart spin z = 0) →
      a = 0 ∧ b = 0)
    (hcube : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 →
      C.W (R (C.J (R (C.W.symm (R (chargedPair z)))))) = spinRotation 18 • chargedPair z)
    (x : Doublet) :
    C.W (R (C.J (R (C.W.symm (R x))))) = spinRotation 18 • x := by
  let M : Doublet →ₗ[ℂ] Doublet :=
    C.W.toLinearMap.comp (R.comp (C.J.comp (R.comp (C.W.symm.toLinearMap.comp R)))) -
      spinRotation 18 • LinearMap.id
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), z.im < 0 → M (chargedPair z) = 0 := by
    filter_upwards [hcube] with z h hi using sub_eq_zero.mpr (h hi)
  have h (L : Doublet →ₗ[ℂ] ℂ) : L (M x) = 0 := by
    apply row_vanishes hind (L.comp M) _ x
    filter_upwards [hz] with z h hi
    rw [LinearMap.comp_apply, h hi, map_zero]
  exact sub_eq_zero.mp (show M x = 0 from Prod.ext (h (LinearMap.fst _ _ _))
    (h (LinearMap.snd _ _ _)))

end StatMech.ThreeState.FourSpin
