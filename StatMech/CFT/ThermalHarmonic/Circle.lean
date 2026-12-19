module

public import StatMech.CFT.ThermalHarmonic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Fourier completeness for strongly continuous actions on the thermal eigenspace. -/
@[expose] public section
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace StatMech.RadialGap.ThermalHarmonic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orbit of a continuous Hilbert-valued circle map lies in the closed span of its
Fourier coefficients. It suffices to use scalar Fourier uniqueness after testing the
map against a vector perpendicular to the span. -/
theorem mem_closure_of_coeff {T : ℝ} [Fact (0 < T)] {f : AddCircle T → H}
    (hf : Continuous f) (V : Submodule ℂ H) (hc : ∀ j, fourierCoeff f j ∈ V)
    (t : AddCircle T) : f t ∈ closure (V : Set H) := by
  rw [← V.topologicalClosure_coe, ← V.orthogonal_orthogonal_eq_closure]
  apply (Vᗮ.mem_orthogonal _).mpr
  intro x hx
  let g : C(AddCircle T, ℂ) := ⟨fun t ↦ ⟪x, f t⟫_ℂ, continuous_const.inner hf⟩
  have hz : fourierCoeff g = 0 := by
    ext1 j
    have hi : Integrable f haarAddCircle :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := integral_inner (𝕜 := ℂ) (hi.fourier_smul (-j)) x
    simp only [inner_smul_right] at h
    exact h.trans ((V.mem_orthogonal' x).mp hx _ (hc j))
  have hs := has_pointwise_sum_fourier_series_of_summable (f := g)
    (by rw [hz]; exact summable_zero) t
  rw [hz] at hs
  simp only [Pi.zero_apply, zero_smul] at hs
  exact hs.unique hasSum_zero

local notation "𝕋" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem fourier_phase (j : ℤ) (t : ℝ) :
    fourier j (t : 𝕋) = Complex.exp ((j : ℂ) * t * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp

private theorem shifted (j : ℤ) (t : ℝ) (x : 𝕋) :
    Complex.exp ((j : ℂ) * t * Complex.I) * fourier (-j) ((t : 𝕋) + x) = fourier (-j) x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add, fourier_phase, fourier_phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Translation of an orbit rotates each Fourier coefficient by its angular weight. -/
theorem weight_fourierCoeff (R : ℝ → H →L[ℂ] H) {f : 𝕋 → H}
    (hf : Continuous f) (ha : ∀ t : ℝ, ∀ x : 𝕋, R t (f x) = f ((t : 𝕋) + x)) (j : ℤ) :
    HasWeight R j (fourierCoeff f j) := by
  intro t
  have hi : Integrable f haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold fourierCoeff
  rw [← (R t).integral_comp_comm (hi.fourier_smul _)]
  conv_rhs =>
    rw [← integral_add_left_eq_self (μ := haarAddCircle)
      (fun x : 𝕋 ↦ fourier (-j) x • f x) (t : 𝕋)]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul, ha, smul_smul, shifted]

omit [CompleteSpace H] in
private theorem mem_span_unit (R : ℝ → H →L[ℂ] H) (E : H →L[ℂ] H) (x : H)
    (he : E x = x) {j : ℤ} (hj : HasWeight R j x) :
    x ∈ Submodule.span ℂ {v | E v = v ∧ ‖v‖ = 1 ∧ ∃ j, HasWeight R j v} := by
  by_cases hx : x = 0
  · rw [hx]
    exact Submodule.zero_mem _
  have hn := norm_pos_iff.mpr hx
  have hc := Complex.ofReal_ne_zero.mpr hn.ne'
  let S := {v | E v = v ∧ ‖v‖ = 1 ∧ ∃ j, HasWeight R j v}
  have hu : (‖x‖ : ℂ)⁻¹ • x ∈ S := by
    refine ⟨by rw [map_smul, he], ?_, j, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
    · intro t
      rw [map_smul, hj t, smul_comm]
  have h := (Submodule.span ℂ S).smul_mem (‖x‖ : ℂ) (Submodule.subset_span hu)
  rw [smul_inv_smul₀ hc] at h
  exact h

variable (R : ℝ → H →L[ℂ] H) (E : H →L[ℂ] H)
  (hzero : ∀ x, R 0 x = x)
  (hper : ∀ x, R (2 * Real.pi) x = x)
  (hadd : ∀ t s x, R (t + s) x = R t (R s x))
  (hcont : ∀ x, Continuous fun t ↦ R t x)
  (hstable : ∀ t x, E (R t (E x)) = R t (E x))

include hzero hper hadd hcont hstable

/-- Every vector on an invariant floor lies in the closed span of its unit weight vectors. -/
theorem weight_span (x : H) : E x ∈ closure (Submodule.span ℂ
    {v | E v = v ∧ ‖v‖ = 1 ∧ ∃ j, HasWeight R j v} : Set H) := by
  have hp : Function.Periodic (fun t ↦ R t (E x)) (2 * Real.pi) := by
    intro t
    simp only [hadd, hper]
  let f : 𝕋 → H := hp.lift
  have hf : Continuous f := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact hcont (E x)
  have ha (t : ℝ) (u : 𝕋) : R t (f u) = f ((t : 𝕋) + u) := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [← AddCircle.coe_add]
    exact (hadd t s _).symm
  have hcoeff (j : ℤ) : E (fourierCoeff f j) = fourierCoeff f j := by
    have hi : Integrable f haarAddCircle :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [fourierCoeff, ← E.integral_comp_comm (hi.fourier_smul _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [map_smul]
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    exact congrArg (fourier (-j) (s : 𝕋) • ·) (hstable s x)
  have hs := mem_closure_of_coeff hf _
    (fun j ↦ mem_span_unit R E _ (hcoeff j) (weight_fourierCoeff R hf ha j)) ((0 : ℝ) : 𝕋)
  change R 0 (E x) ∈ _ at hs
  rwa [hzero] at hs

/-- A strongly continuous circle action is trivial on the thermal floor whenever the
normalized orbit kernels on its unit angular eigenvectors have the thermal form. -/
theorem rotation_fixed_of_continuous
    (hk : ∀ j v, E v = v → ‖v‖ = 1 → HasWeight R j v → ∃ f : ℂ → H, HasKernel j f) :
    ∀ θ v, R θ (E v) = E v :=
  rotation_fixed R E (weight_span R E hzero hper hadd hcont hstable) hk

end StatMech.RadialGap.ThermalHarmonic
