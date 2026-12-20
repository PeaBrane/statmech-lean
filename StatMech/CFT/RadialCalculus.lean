module

public import StatMech.Analysis.EnergyBounds
public import StatMech.CFT.RadialGap
import Mathlib.Tactic.Linarith

/-!
# Spectral cutoffs for the radial semigroup

Use the continuous functional calculus at a single radius. At an atom, the upper
norm estimate from smaller windows meets the lower quadratic form bound. No
discreteness or compactness assumption on the transfer operators is needed.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.RadialGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem sharp_bound {x y : H} {c : ℝ} (hc : 0 ≤ c)
    (hl : c * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) (hu : ‖y‖ ≤ c * ‖x‖) : y = (c : ℂ) • x := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h : ‖(c : ℂ) • x - y‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_of_nonneg hc, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left hl hc]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))).symm

private theorem energy_atom (T : H →L[ℂ] H) (hp : T.IsPositive) (p : ℝ) (h : 0 < p)
    (a : ℝ) (x : H) (hx : ∀ b < a, (energySpace T b).starProjection x = 0) :
    cfc (fun t : ℝ ↦ t ^ p) T ((energySpace T a).starProjection x) =
      (↑(Real.exp (-a) ^ p : ℝ) : ℂ) • (energySpace T a).starProjection x := by
  let y := (energySpace T a).starProjection x
  have hy : y ∈ energySpace T a := Submodule.starProjection_apply_mem _ _
  apply sharp_bound (Real.rpow_pos_of_pos (Real.exp_pos _) p).le
  · have he := energy_low T hp p h a y
    rwa [(Submodule.starProjection_eq_self_iff.mpr hy)] at he
  have ht : Tendsto (fun b : ℝ ↦ Real.exp (-b) ^ p * ‖y‖) (𝓝[<] a)
      (𝓝 (Real.exp (-a) ^ p * ‖y‖)) :=
    ((Real.continuous_exp.comp continuous_neg).rpow_const fun _ ↦
      Or.inr h.le).continuousWithinAt.tendsto.mul_const _
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  apply energy_tail T hp p h b
  have hle := energySpace_mono T (show b ≤ a from le_of_lt hb)
  rw [← Submodule.ker_starProjection, LinearMap.mem_ker]
  exact (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) x).trans
    (hx b hb)

private theorem threshold {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Real.exp (-a) ^ (-Real.log r) = r ^ a := by
  rw [← Real.exp_mul, neg_mul_neg, mul_comm, ← Real.rpow_def_of_pos hr]

/-- The energy windows of a strongly continuous multiplicative family of positive
operators. Its dilation field is definitionally the original family. -/
def Spectrum.ofSemigroup (D : ℝ → H →L[ℂ] H)
    (hp : ∀ r, 0 < r → r < 1 → (D r).IsPositive)
    (hm : ∀ r s, 0 < r → r < 1 → 0 < s → s < 1 → D (r*s) = (D r).comp (D s))
    (hc : ∀ x, ContinuousOn (fun r ↦ D r x) (Set.Ioo (0 : ℝ) 1)) : Spectrum H :=
  let T := D (Real.exp (-1))
  have ht : T.IsPositive := hp _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos))
  {
    D := D
    P := fun b ↦ (energySpace T b).starProjection
    nested := fun a b hab x ↦ Submodule.starProjection_eq_self_iff.mpr
      (energySpace_mono T hab ((energySpace T a).starProjection_apply_mem x))
    right := energySpace_right T
    low := by
      intro r hr hr' b x
      rw [semigroup_cfc D hp hm hc r hr hr', ← threshold hr b]
      exact energy_low T ht _ (neg_pos.mpr (Real.log_neg hr hr')) b x
    tail := by
      intro r hr hr' b x
      rw [semigroup_cfc D hp hm hc r hr hr', ← threshold hr b]
      exact energy_tail T ht _ (neg_pos.mpr (Real.log_neg hr hr')) b _
        (Submodule.sub_starProjection_mem_orthogonal _)
    atom := by
      intro a x hx r hr hr'
      rw [semigroup_cfc D hp hm hc r hr hr', ← threshold hr a]
      exact energy_atom T ht _ (neg_pos.mpr (Real.log_neg hr hr')) a x hx
  }

end StatMech.RadialGap
