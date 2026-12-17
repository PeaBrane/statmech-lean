module

public import StatMech.FK.Arms
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! OpenAI 223a §§16.1 and 16.3. Weak convergence and two events with different
rim clearances suffice. No continuity-set assumption on winding events is needed. -/
@[expose] public section
open Filter Real Topology MeasureTheory
namespace StatMech.FK

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
  {μ : ProbabilityMeasure Ω} {ν : ℕ → ProbabilityMeasure Ω}

/-- The open lower and closed upper witnesses may be different events.
The factor two in the lower comparison allows the arm of either color. -/
theorem one_arm_bracket (hw : Tendsto ν atTop (𝓝 μ)) {O F : Set Ω}
    (ho : IsOpen O) (hf : IsClosed F) {b : ℕ → ℝ}
    (hmesh : ∀ᶠ r in atTop, (ν r : Measure Ω).real O ≤ 2 * b r ∧
      b r ≤ (ν r : Measure Ω).real F)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : x ≤ (μ : Measure Ω).real O) (hu : (μ : Measure Ω).real F ≤ y) :
    ∀ᶠ r in atTop, x / 4 ≤ b r ∧ b r ≤ 2 * y := by
  have hl' : ENNReal.ofReal (x / 2) < (μ : Measure Ω) O :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mpr
      ((half_lt_self hx).trans_le hl)
  have hu' : (μ : Measure Ω) F < ENNReal.ofReal (2 * y) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (hu.trans_lt (by linarith))
  have lo := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hf
  filter_upwards [hmesh, eventually_lt_of_lt_liminf (hl'.trans_le lo),
    eventually_lt_of_limsup_lt (hi.trans_lt hu')] with r h hr hs
  have ha : x / 2 < (ν r : Measure Ω).real O :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp hr
  have hb : (ν r : Measure Ω).real F < 2 * y :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hs
  exact ⟨by linarith [h.1], h.2.trans hb.le⟩

/-- Transfer a continuum power law to a lattice arm exponent. In the square-bond
application the continuum exponent is 5/48. The model-specific inputs are
weak convergence, the two rim comparisons, and quasi-multiplicativity. -/
theorem one_arm_exponent (p : ℕ → ℝ) (arm : ℕ → ℕ → ℝ) {α c C d D : ℝ}
    (hp : ∀ r, 0 < p r) (hm : Antitone p) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 < C)
    (hqm : ∀ᶠ M : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      c * p (r * M) ≤ p r * arm r (r * M) ∧ p r * arm r (r * M) ≤ C * p (r * M))
    (hw : Tendsto ν atTop (𝓝 μ)) (hd : 0 < d) (hD : 0 < D)
    (hcollar : ∀ᶠ M : ℕ in atTop, ∃ O F : Set Ω, IsOpen O ∧ IsClosed F ∧
      d * (M : ℝ) ^ (-α) ≤ (μ : Measure Ω).real O ∧
      (μ : Measure Ω).real F ≤ D * (M : ℝ) ^ (-α) ∧
      ∀ᶠ r : ℕ in atTop, (ν r : Measure Ω).real O ≤ 2 * arm r (r * M) ∧
        arm r (r * M) ≤ (ν r : Measure Ω).real F) :
    Tendsto (fun R : ℕ ↦ -log (p R) / log R) atTop (𝓝 α) := by
  apply arm_exponent p arm hp hm ha hc hC hqm
  intro ε hε
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcollar, eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (max (-log (d / 4)) (log (2 * D)) / ε))]
    with M h hM hbig
  obtain ⟨O, F, ho, hf, hlo, hhi, hmesh⟩ := h
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hb := (div_le_iff₀ hε).mp hbig
  change max (-log (d / 4)) (log (2 * D)) ≤ log (M : ℝ) * ε at hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  filter_upwards [one_arm_bracket hw ho hf hmesh (by positivity) (by positivity) hlo hhi]
    with r hr
  have hl' : d / 4 * (M : ℝ) ^ (-α) ≤ arm r (r * M) := by linarith [hr.1]
  have hu' : arm r (r * M) ≤ 2 * D * (M : ℝ) ^ (-α) := by linarith [hr.2]
  have hpos : 0 < d / 4 * (M : ℝ) ^ (-α) := by positivity
  have hlow := log_le_log hpos hl'
  have hupp := log_le_log (hpos.trans_le hl') hu'
  rw [log_mul (by positivity) (by positivity), log_rpow hM'] at hlow hupp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end StatMech.FK
