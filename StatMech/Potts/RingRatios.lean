module

public import StatMech.Analysis.DilationSlope
public import StatMech.Potts.DyadicCross
public import StatMech.Potts.FiniteRings
public import StatMech.Potts.RadialLimit

/-! A uniform annulus bound and fixed-shape limits suffice for the existence
of the one-arm dilation ratios. The value of the exponent is a separate issue. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.SquareBox
open Increasing

/-- One constant independent of both the radius and the containing box. -/
def UniformRings : Prop :=
  ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ m in atTop, FreeRings δ N m

theorem UniformRings.cuts (hr : UniformRings) : AnnularCuts := by
  obtain ⟨N, δ, hd, h⟩ := hr
  exact annularCuts_of_freeRings (N := N) (lt_min hd zero_lt_one) (min_le_right _ _)
    (h.mono fun _ hf n hn hm ↦ (min_le_left _ _).trans (hf n hn hm))

variable {p : ℝ → ℝ} {α : ℝ}

theorem UniformRings.fixed_pos (hr : UniformRings) {r b : ℝ} (hpos : 0 < r)
    (hp : Tendsto (fun R ↦ annulus R r) atTop (𝓝 b)) : 0 < b := by
  obtain ⟨N, δ, hd, h⟩ := hr
  exact fixed_pos_of_radial (N := N) hd
    (h.mono fun _ hf _ hn hN ↦ hf.radial hd hn hN) hpos hp

variable (hr : UniformRings)
    (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun R ↦ annulus R r) atTop (𝓝 (p r)))

include hr hf

theorem UniformRings.positive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < p r := by
  filter_upwards [self_mem_nhdsWithin, hf] with r hpos hp
  exact hr.fixed_pos hpos hp

theorem UniformRings.ratio_limits {t : ℝ} (ht : 1 < t) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun R ↦ euclideanArm (t * R) / euclideanArm R) atTop (𝓝 a) ∧
      Tendsto (fun r ↦ p (r / t) / p r) (𝓝[>] 0) (𝓝 a) :=
  AnnularInput.limits (hr.positive hf) hf hr.cuts.common ht

theorem UniformRings.input
    (hs : Tendsto (fun R ↦ -Real.log (euclideanArm R) / Real.log R) atTop (𝓝 α)) :
    AnnularInput p α :=
  hr.cuts.input (hr.positive hf) hf hs

/-- No exponent is given. Its existence follows from a single doubling limit.
The value 2/15 is a further identification problem. -/
theorem UniformRings.regular :
    ∃ α : ℝ, 0 ≤ α ∧ AnnularInput p α ∧
      (∀ t : ℝ, 1 < t → Tendsto (fun R ↦ euclideanArm (t * R) / euclideanArm R)
        atTop (𝓝 (t ^ (-α)))) ∧
      ∀ s : ℝ, 0 < s → Tendsto (fun r ↦ p (s * r) / p r) (𝓝[>] 0) (𝓝 (s ^ α)) := by
  obtain ⟨a, ha, h₂, _⟩ := hr.ratio_limits hf (show (1 : ℝ) < 2 from one_lt_two)
  have hp := (eventually_gt_atTop (0 : ℝ)).mono fun R h ↦ euclideanArm_pos R h
  obtain ⟨α, hs⟩ := slope_of_ratio ha hp euclideanArm_antitone h₂
  have h := hr.input hf hs
  refine ⟨α, ?_, h, fun _ ht ↦ (h.dilation ht).1, h.ratio⟩
  apply ge_of_tendsto hs
  filter_upwards [eventually_gt_atTop 1] with R hR
  have hpos := zero_lt_one.trans hR
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (euclideanArm_pos R hpos).le
    (euclideanArm_le_one R hpos))) (Real.log_nonneg hR.le)

end StatMech.ThreeState.SquareBox
