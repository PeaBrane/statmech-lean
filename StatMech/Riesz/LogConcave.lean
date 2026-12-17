module

public import StatMech.Riesz.Chamber
public import OAI.Analysis.KLS.Convexity.Prekopa

@[expose] public section

/-!
# Log-concavity of the Palm density

The Palm density is `exp(-β H) / Z` on the open convex chamber and zero outside, with `H` convex.
Hence it is a log-concave probability density in the sense of the vendored OpenAI files, and every
affine statistic `y ↦ L y + c` has a log-concave survival function `t ↦ P(t ≤ L y + c)`.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set
open OAI.LeanBlast.KLS

variable {N : ℕ} {a β : ℝ}

theorem densityMeasure_palmDensity (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    densityMeasure (palmDensity a β N) = palmLaw a β N :=
  (palmLaw_eq_withDensity ha0 ha1 hβ hN).symm

theorem palmDensity_pos_iff (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N)
    {y : Config N} : 0 < palmDensity a β N y ↔ y ∈ chamber N := by
  have hZ := ENNReal.toReal_pos (palmWeight_univ_pos (a := a) (β := β) ha0 ha1 hβ hN).ne'
    (palmWeight_univ_lt_top (a := a) (β := β) ha0 ha1 hβ hN).ne
  unfold palmDensity
  by_cases hy : y ∈ chamber N
  · simp only [indicator_of_mem hy, hy, iff_true]
    exact div_pos (Real.exp_pos _) hZ
  · simp [hy]

theorem isLogConcaveDensity_palmDensity (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    IsLogConcaveDensity (palmDensity a β N) where
  nonnegative := palmDensity_nonneg
  measurable := measurable_palmDensity ha0 ha1 hN
  probability := by
    rw [densityMeasure_palmDensity ha0 ha1 hβ hN]
    exact isProbabilityMeasure_palmLaw ha0 ha1 hβ hN
  log_concave := by
    have hZ := ENNReal.toReal_pos (palmWeight_univ_pos (a := a) (β := β) ha0 ha1 hβ hN).ne'
      (palmWeight_univ_lt_top (a := a) (β := β) ha0 ha1 hβ hN).ne
    have hset : {y | 0 < palmDensity a β N y} = chamber N := by
      ext y; exact palmDensity_pos_iff ha0 ha1 hβ hN
    rw [hset]
    have hc : ConcaveOn ℝ (chamber N) fun y ↦
        -(β * energy a N y) - Real.log (palmWeight a β N univ).toReal :=
      ((convexOn_energy ha0 ha1 hN).smul hβ).neg.add (concaveOn_const _ convex_chamber)
    refine hc.congr fun y hy ↦ ?_
    simp only [palmDensity, indicator_of_mem hy, boltzmann]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- Log-concavity is preserved by translating the argument. -/
theorem isLogConcaveFunction_comp_add_const {f : ℝ → ℝ} (hf : IsLogConcaveFunction f) (c : ℝ) :
    IsLogConcaveFunction fun t ↦ f (t + c) := by
  refine isLogConcaveFunction_of_rpow_le (fun t ↦ hf.nonnegative _) fun x y s hs0 hs1 ↦ ?_
  have h := hf.rpow_le (x + c) (y + c) hs0 hs1
  convert h using 2
  simp only [smul_eq_mul]
  ring

/-- The survival function of an affine statistic of a log-concave density is log-concave. -/
theorem isLogConcaveFunction_survival_affine {n : ℕ} {ρ : Space n → ℝ}
    (hρ : IsLogConcaveDensity ρ) (L : Space n →L[ℝ] ℝ) (c : ℝ) :
    IsLogConcaveFunction fun t ↦ (densityMeasure ρ {y | t ≤ L y + c}).toReal := by
  have h := isLogConcaveFunction_comp_add_const (linearSurvival_isLogConcaveFunction hρ L) (-c)
  convert h using 3 with t
  simp only [linearSurvival]
  congr 2
  ext y
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Survival functions of affine statistics under the Palm law are log-concave. -/
theorem isLogConcaveFunction_palm_survival (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β)
    (hN : 1 ≤ N) (L : Config N →L[ℝ] ℝ) (c : ℝ) :
    IsLogConcaveFunction fun t ↦ (palmLaw a β N {y | t ≤ L y + c}).toReal := by
  have h := isLogConcaveFunction_survival_affine
    (isLogConcaveDensity_palmDensity ha0 ha1 hβ hN) L c
  rwa [densityMeasure_palmDensity ha0 ha1 hβ hN] at h

end

end Peapods.NegativeRiesz
