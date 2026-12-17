module

public import StatMech.Analysis.Annuli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed-ratio passage in §16.3 of OpenAI 223a, equation (16.10).
Here p R is the arm probability from a fixed admissible inner radius, and
arm r R is the annular probability. The estimates on arm are inputs. -/
@[expose] public section
open Filter Real Topology
namespace StatMech.FK

/-- Quasi-multiplicativity and the fixed-ratio logarithmic envelopes imply the
lattice exponent. The radius threshold may depend on both the ratio and the error. -/
theorem arm_exponent (p : ℕ → ℝ) (arm : ℕ → ℕ → ℝ) {α c C : ℝ}
    (hp : ∀ r, 0 < p r) (hm : Antitone p) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 < C)
    (hqm : ∀ᶠ M : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      c * p (r * M) ≤ p r * arm r (r * M) ∧ p r * arm r (r * M) ≤ C * p (r * M))
    (henv : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ᶠ r : ℕ in atTop,
      |-log (arm r (r * M)) - α * log M| ≤ ε * log M) :
    Tendsto (fun R : ℕ ↦ -log (p R) / log R) atTop (𝓝 α) := by
  apply Annuli.exponent (F := fun r ↦ -log (p r))
    (fun _ j h ↦ neg_le_neg (log_le_log (hp j) (hm h))) ha
  intro δ hd
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hδ : 0 < δ / 2 := by positivity
  obtain ⟨M, hM, hq, he, hh⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    (hqm.and ((henv _ hδ).and (hl.eventually
      (eventually_ge_atTop (max (-log c) (log C) / (δ / 2))))))).exists
  refine ⟨M, hM, ?_⟩
  have hb := (div_le_iff₀ hδ).mp hh
  change max (-log c) (log C) ≤ log (M : ℝ) * (δ / 2) at hb
  filter_upwards [hq, he] with r harm h
  have hpos := (mul_pos hc (hp (r * M))).trans_le harm.1
  have hx := pos_of_mul_pos_right hpos (hp r).le
  have hlower := log_le_log (mul_pos hc (hp _)) harm.1
  have hupper := log_le_log hpos harm.2
  rw [log_mul hc.ne' (hp _).ne', log_mul (hp _).ne' hx.ne'] at hlower
  rw [log_mul hC.ne' (hp _).ne', log_mul (hp _).ne' hx.ne'] at hupper
  obtain ⟨hl, hu⟩ := abs_le.mp h
  obtain ⟨hc', hC'⟩ := max_le_iff.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end StatMech.FK
