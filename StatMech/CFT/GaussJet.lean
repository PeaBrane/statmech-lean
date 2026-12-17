module

public import StatMech.CFT.FourSpin
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Ring

/-! Cubic expansions of the four normalized Gauss residuals, with analytic remainders. -/
@[expose] public section
noncomputable section
open Filter Topology FormalMultilinearSeries
namespace StatMech.ThreeState.FourSpin

/-- An expansion at the origin with an analytic remainder after the cubic term. -/
def Jet (f : ℂ → ℂ) (a b c d : ℂ) : Prop :=
  ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = a + b * z + c * z ^ 2 + d * z ^ 3 + z ^ 4 * R z

private theorem peel {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p 0) (z : ℂ) : f z = p.coeff 0 + z * dslope f 0 z := by
  rw [coeff, h.coeff_zero]
  have he := sub_smul_dslope f 0 z
  rw [sub_zero, smul_eq_mul] at he
  rw [he, add_sub_cancel]

/-- Four successive difference quotients give the analytic tail, including its value at zero. -/
theorem jet_of_series {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p 0) : Jet f (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) := by
  have h₁ := h.dslope_fslope
  have h₂ := h₁.dslope_fslope
  have h₃ := h₂.dslope_fslope
  refine ⟨_, h₃.dslope_fslope.analyticAt, Eventually.of_forall fun z ↦ ?_⟩
  rw [peel h z, peel h₁ z, peel h₂ z, peel h₃ z]
  simp only [coeff_fslope]
  ring

theorem Jet.mul {f g : ℂ → ℂ} {a b c d a' b' c' d' : ℂ}
    (hf : Jet f a b c d) (hg : Jet g a' b' c' d') :
    Jet (fun z ↦ f z * g z) (a * a') (a * b' + b * a')
      (a * c' + b * b' + c * a') (a * d' + b * c' + c * b' + d * a') := by
  obtain ⟨R, hR, he⟩ := hf
  obtain ⟨S, hS, he'⟩ := hg
  refine ⟨fun z ↦ R z * (a' + b' * z + c' * z ^ 2 + d' * z ^ 3 + z ^ 4 * S z) +
    (a + b * z + c * z ^ 2 + d * z ^ 3) * S z + (b * d' + c * c' + d * b') +
    (c * d' + d * c') * z + d * d' * z ^ 2, by fun_prop, ?_⟩
  filter_upwards [he, he'] with z hz hz'
  rw [hz, hz']
  ring

theorem cpow_jet (e : ℂ) : Jet (fun z : ℂ ↦ (1 - z) ^ e) 1 (-e)
    (e * (e - 1) / 2) (-(e * (e - 1) * (e - 2) / 6)) := by
  have h := jet_of_series
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (-e)).hasFPowerSeriesAt
  simp only [Complex.cpow_neg, one_div, inv_inv, coeff_ofScalars, Ring.choose_eq_smul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_natCast, smul_eq_mul] at h
  norm_num [Nat.factorial] at h
  convert h using 1 <;> ring

def g1 (q : Channel) : ℂ := a q * b q / c q

def g2 (q : Channel) : ℂ :=
  a q * (a q + 1) * b q * (b q + 1) / (2 * c q * (c q + 1))

def g3 (q : Channel) : ℂ :=
  a q * (a q + 1) * (a q + 2) * b q * (b q + 1) * (b q + 2) /
    (6 * c q * (c q + 1) * (c q + 2))

theorem gauss_jet (q : Channel) : Jet (gauss q) 1 (g1 q) (g2 q) (g3 q) := by
  have h : HasFPowerSeriesAt (gauss q)
      (ordinaryHypergeometricSeries ℂ (a q) (b q) (c q)) 0 :=
    ((ordinaryHypergeometricSeries ℂ (a q) (b q) (c q)).hasFPowerSeriesOnBall
      (by rw [radius]; exact zero_lt_one)).hasFPowerSeriesAt
  have hj := jet_of_series h
  simp only [ordinaryHypergeometricSeries, coeff_ofScalars] at hj
  convert hj using 1 <;>
    norm_num [g1, g2, g3, ordinaryHypergeometricCoefficient, Nat.factorial,
      ascPochhammer_succ_eval, div_eq_mul_inv, mul_inv_rev] <;> ring

def r1 (q : Channel) : ℂ := g1 q - exponent q

def r2 (q : Channel) : ℂ :=
  g2 q - exponent q * g1 q + exponent q * (exponent q - 1) / 2

def r3 (q : Channel) : ℂ :=
  g3 q - exponent q * g2 q + exponent q * (exponent q - 1) / 2 * g1 q -
    exponent q * (exponent q - 1) * (exponent q - 2) / 6

/-- The residual is the product of the principal power and the Gauss factor. -/
theorem residual_jet (q : Channel) : Jet (residual q) 1 (r1 q) (r2 q) (r3 q) := by
  unfold residual r1 r2 r3
  convert (cpow_jet (exponent q)).mul (gauss_jet q) using 1 <;> ring

end StatMech.ThreeState.FourSpin
