module

public import StatMech.CMR.TwoClusters

/-!
# A common two-cluster interval for all periodic limits

For every d ≥ 768 the closed interval [6/d, 1/√(21d)] has positive length.
Throughout the interval, the rational comparison gives a uniform lower
bound on the probability of belonging to either prescribed infinite cluster.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace StatMech.CMR

variable {d : ℕ} {β : ℝ}

/-- The interval includes a nonempty open interval already in dimension 768. -/
theorem blueInterval_nonempty (hd : 768 ≤ d) :
    (Set.Ioo (6 / (d : ℝ)) (1 / Real.sqrt (21 * d))).Nonempty := by
  have hpos : 0 < d := by omega
  have hD : (768 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Set.nonempty_Ioo, ← Real.sqrt_one, ← Real.sqrt_div (by norm_num),
    Real.lt_sqrt (by positivity)]
  field_simp
  linarith

private theorem interval_pos (hd : 768 ≤ d) (hlo : 6 / d ≤ β) : 0 < β := by
  have : 0 < d := by omega
  exact lt_of_lt_of_le (by positivity) hlo

private theorem interval_floor (hd : 768 ≤ d) (hlo : 6 / d ≤ β)
    (hhi : β ≤ 1 / Real.sqrt (21 * d)) :
    β * (5 / 7) / (1 + 4 * β) ≤ blueFloor β (2 * d) := by
  have hβ := interval_pos hd hlo
  have hd' : 0 < d := by omega
  have hsq := (sq_le_sq₀ hβ.le (by positivity)).mpr hhi
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hsq
  refine le_trans ?_ (blueFloor_lower_bound β hβ.le (2 * d))
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ.le) (by positivity)
  push_cast
  linarith

/-- The walk criterion holds simultaneously throughout the interval. -/
theorem walk_le_blueFloor_interval (hd : 768 ≤ d) (hlo : 6 / d ≤ β)
    (hhi : β ≤ 1 / Real.sqrt (21 * d)) :
    2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor β (2 * d) := by
  have hβ := interval_pos hd hlo
  have hd' : 0 < d := by omega
  have hm : 0 < d / 16 := by omega
  have hD : 14 * ((d : ℝ) + 24) ≤ 240 * ((d / 16 : ℕ) : ℝ) := by
    exact_mod_cast (show 14 * (d + 24) ≤ 240 * (d / 16) by omega)
  calc
    _ ≤ 30 / (7 * ((d : ℝ) + 24)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ β * (5 / 7) / (1 + 4 * β) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(div_le_iff₀ (Nat.cast_pos.mpr hd')).mp hlo]
    _ ≤ _ := interval_floor hd hlo hhi

private theorem interval_label (hd : 768 ≤ d) (hlo : 6 / d ≤ β)
    (hhi : β ≤ 1 / Real.sqrt (21 * d)) :
    1 / 6 ≤ labelFloor β (2 * d) / 2 := by
  have hβ := interval_pos hd hlo
  have hD : (768 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : β ≤ 1 / 56 := by
    refine hhi.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hfloor : β * (2 / 3) ≤ 2 * β * labelFloor β (2 * d) := by
    calc
      _ ≤ β * (5 / 7) / (1 + 4 * β) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      _ ≤ _ := interval_floor hd hlo hhi
      _ = (1 - Real.exp (-4 * β)) / 2 * labelFloor β (2 * d) := by
        rw [blueFloor, labelFloor, mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-4 * β)])
        (labelFloor_pos _ _).le
  rw [mul_comm 2 β, mul_assoc, mul_le_mul_iff_right₀ hβ] at hfloor
  linarith

namespace Torus
open Canonical BK

variable {μ : ProbabilityMeasure (Config (Fin d → ℤ))}

/-- Each fixed vertex belongs to the infinite blue cluster of either specified
overlap sign with probability at least 1/6, uniformly over the interval. -/
theorem PeriodicLimit.percolation_interval (h : PeriodicLimit d β μ) (hd : 768 ≤ d)
    (hlo : 6 / d ≤ β) (hhi : β ≤ 1 / Real.sqrt (21 * d)) (o : Fin d → ℤ) (s : Bool) :
    1 / 6 ≤ (μ : Measure (Config (Fin d → ℤ))).real {ω | q ω o = s ∧ InfiniteAt (b ω) o} :=
  (interval_label hd hlo hhi).trans (h.percolation (interval_pos hd hlo) (by omega)
    (walk_le_blueFloor_interval hd hlo hhi) o s)

/-- Every periodic limit has exactly one infinite blue cluster of each sign
throughout the closed inverse-temperature interval. -/
theorem PeriodicLimit.exactly_two_interval (h : PeriodicLimit d β μ) (hd : 768 ≤ d)
    (hlo : 6 / d ≤ β) (hhi : β ≤ 1 / Real.sqrt (21 * d)) :
    ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))),
      ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 :=
  h.exactly_two_of_floor (interval_pos hd hlo) (by omega) (walk_le_blueFloor_interval hd hlo hhi)

/-- Periodic limits with exactly two infinite blue components exist at every point
of the interval. -/
theorem exists_exactly_two_interval (hd : 768 ≤ d) (hlo : 6 / d ≤ β)
    (hhi : β ≤ 1 / Real.sqrt (21 * d)) :
    ∃ μ, PeriodicLimit d β μ ∧ ∀ᵐ ω ∂(μ : Measure (Config (Fin d → ℤ))),
      ExactlyOneEach (b ω) (q ω) ∧ Nat.card (InfiniteComponents (b ω)) = 2 := by
  obtain ⟨μ, hμ⟩ := exists_periodicLimit d β (interval_pos hd hlo).le
  exact ⟨μ, hμ, hμ.exactly_two_interval hd hlo hhi⟩

end Torus

end StatMech.CMR
