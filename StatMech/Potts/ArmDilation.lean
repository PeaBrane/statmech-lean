module

public import StatMech.Analysis.DilationExponent
public import StatMech.Potts.HitFactor
public import StatMech.Potts.LawArms

/-!
# One-arm ratios without a sharp one-arm amplitude

Compare two outer circles from the very same inner disc. The local response cancels.
The fixed-annulus limit gives existence of the dilation ratio, and only then can
the logarithmic exponent identify its value. Real outer lengths avoid rounding.
-/
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Real

namespace StatMech.ThreeState.SquareBox
open Network SpinExhaustion

/-- Real outer length R in lattice units. The inner disc has radius Rr. -/
def annulus (R r : ℝ) : ℝ :=
  (freeLaw : Measure BondSpace).real
    {ω | ∃ x y : ℤ × ℤ, ‖squarePoint 0 x‖ < R * r ∧
      R ≤ ‖squarePoint 0 y‖ ∧ (openGraph squareLattice ω).Reachable x y}

theorem annulus_nat (k : ℕ) (r : ℝ) : annulus (k + 1 : ℝ) r = ballArm k r :=
  (ballArm_eq k r).symm

/-- The two comparisons use the same θ since (tR)(r/t) = Rr.
The starting length may depend on both t and r. -/
def CommonResponse : Prop :=
  ∀ t : ℝ, 1 < t → ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop, ∃ θ : ℝ,
      |euclideanArm (t * R) - θ * annulus (t * R) (r / t)| ≤ ε r * (θ * annulus (t * R) (r / t)) ∧
      |euclideanArm R - θ * annulus R r| ≤ ε r * (θ * annulus R r)

structure AnnularInput (p : ℝ → ℝ) (α : ℝ) : Prop where
  pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < p r
  fixed : ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun R ↦ annulus R r) atTop (𝓝 (p r))
  decay : Tendsto (fun R ↦ -log (euclideanArm R) / log R) atTop (𝓝 α)
  compare : CommonResponse

namespace AnnularInput

variable {p : ℝ → ℝ} {α : ℝ} (H : AnnularInput p α)

private theorem mul_zero_right {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r ↦ s * r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id) (s := Set.Ioi 0)).const_mul s
  exact (eventually_mem_nhdsWithin).mono fun _ hr ↦ mul_pos hs hr

/-- The ratio limits exist before assigning any numerical value to the exponent. -/
theorem limits (pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < p r)
    (fixed : ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun R ↦ annulus R r) atTop (𝓝 (p r)))
    (compare : CommonResponse) {t : ℝ} (ht : 1 < t) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun R ↦ euclideanArm (t * R) / euclideanArm R) atTop (𝓝 a) ∧
      Tendsto (fun r ↦ p (r / t) / p r) (𝓝[>] 0) (𝓝 a) := by
  have hpos := zero_lt_one.trans ht
  have hmul : Tendsto (fun R ↦ t * R) atTop atTop := tendsto_id.const_mul_atTop hpos
  have hdiv : Tendsto (fun r ↦ r / t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    simpa only [div_eq_inv_mul] using mul_zero_right (inv_pos.mpr hpos)
  obtain ⟨ε, he, hc⟩ := compare t ht
  have he' : Tendsto (fun r ↦ 4 * |ε r|) (𝓝[>] 0) (𝓝 0) := by
    simpa using he.abs.const_mul 4
  have hp : ∀ᶠ R in atTop, 0 < euclideanArm R :=
    (eventually_gt_atTop 0).mono fun R hR ↦ euclideanArm_pos R hR
  obtain ⟨a, ha, h₁, h₂⟩ := tendsto_of_ratio_proxy_filter
    (f := fun R ↦ euclideanArm (t * R) / euclideanArm R)
    (g := fun r R ↦ annulus (t * R) (r / t) / annulus R r)
    (c := fun r ↦ p (r / t) / p r) he'
    (by
      filter_upwards [pos, hdiv.eventually pos] with r hr hr'
      exact div_pos hr' hr)
    (by
      filter_upwards [pos, fixed, hdiv.eventually fixed] with r hr hA hB
      exact (hB.comp hmul).div hA hr.ne')
    (by
      filter_upwards [pos, fixed, hc, he.abs.eventually
        (gt_mem_nhds (show |(0 : ℝ)| < 1/2 by norm_num))] with r hr hA hθ heps
      filter_upwards [hp, hA.eventually (lt_mem_nhds hr), hθ] with R hπ hb h
      obtain ⟨θ, hx, hy⟩ := h
      have hq := hitFactor_cancel
        (show 0 ≤ annulus (t * R) (r / t) from measureReal_nonneg) hπ.le hb.le heps.le hx hy
      rw [div_sub_div _ _ hπ.ne' hb.ne', abs_div, abs_of_pos (mul_pos hπ hb),
        div_le_iff₀ (mul_pos hπ hb)]
      exact hq.trans_eq (by field_simp))
  exact ⟨a, ha, h₁, h₂⟩

include H

theorem dilation {t : ℝ} (ht : 1 < t) :
    Tendsto (fun R ↦ euclideanArm (t * R) / euclideanArm R) atTop (𝓝 (t ^ (-α))) ∧
    Tendsto (fun r ↦ p (r / t) / p r) (𝓝[>] 0) (𝓝 (t ^ (-α))) := by
  have hp : ∀ᶠ R in atTop, 0 < euclideanArm R :=
    (eventually_gt_atTop 0).mono fun R hR ↦ euclideanArm_pos R hR
  obtain ⟨a, ha, h₁, h₂⟩ := limits H.pos H.fixed H.compare ht
  have heq := dilation_ratio_eq ht ha hp H.decay h₁
  rw [heq] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem ratio (s : ℝ) (hs : 0 < s) :
    Tendsto (fun r ↦ p (s * r) / p r) (𝓝[>] 0) (𝓝 (s ^ α)) := by
  rcases lt_trichotomy s 1 with h | rfl | h
  · have h' := (H.dilation (one_lt_inv₀ hs |>.mpr h)).2
    simpa only [Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv, div_eq_inv_mul] using h'
  · simp only [one_mul, Real.one_rpow]
    exact tendsto_const_nhds.congr' (H.pos.mono fun r hr ↦ (div_self hr.ne').symm)
  · have h' := ((H.dilation h).2.comp (mul_zero_right hs)).inv₀
      (Real.rpow_pos_of_pos hs (-α)).ne'
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hs.ne', inv_div,
      Real.rpow_neg hs.le, inv_inv] using h'

theorem arm_pos {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝[>] 0)) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ j in atTop, 0 < p (s * ρ j) :=
  ((mul_zero_right hs).comp hρ).eventually H.pos

theorem arm {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝[>] 0)) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ j in atTop, Tendsto (fun k ↦ ballArm k (s * ρ j)) atTop (𝓝 (p (s * ρ j))) := by
  filter_upwards [((mul_zero_right hs).comp hρ).eventually H.fixed] with j hj
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, annulus_nat] using hj.comp ht

end AnnularInput
end StatMech.ThreeState.SquareBox
