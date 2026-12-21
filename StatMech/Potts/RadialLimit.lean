module

public import StatMech.Potts.RingTransfer
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positivity of fixed annulus limits

For a given ratio, a single dyadic depth suffices along a sequence of outer radii.
The finite-box lower bound passes to the free law before the outer radius grows.
-/
public section
noncomputable section
open Classical Filter Topology MeasureTheory

namespace StatMech.ThreeState.SquareBox

/-- A uniform radial crossing bound makes any existing fixed-ratio limit positive. -/
theorem fixed_pos_of_radial {δ : ℝ} {N : ℕ} (hd : 0 < δ)
    (h : ∀ᶠ m in atTop, ∀ n : ℕ, 24 ≤ n → N ≤ n → ∀ k : ℕ, 0 < k → 4 * (2 ^ k * n) ≤ m →
      δ ^ (2 * k) ≤ Reveal.event (squareFK m) ((Increasing.cross n ((2 : ℝ) ^ k * n)).atBox m))
    {r p : ℝ} (hr : 0 < r) (hp : Tendsto (fun R ↦ annulus R r) atTop (𝓝 p)) : 0 < p := by
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hr
  obtain ⟨k, hk, hkr⟩ :=
    ((eventually_gt_atTop 0).and (hpow.eventually (eventually_ge_atTop 1))).exists
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ k * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  refine (pow_pos hd (2 * k)).trans_le (ge_of_tendsto (hp.comp ht) ?_)
  filter_upwards [eventually_ge_atTop 24, eventually_ge_atTop N] with n hn hN
  have hcross : δ ^ (2 * k) ≤ (Increasing.cross n ((2 : ℝ) ^ k * n)).prob := by
    refine ge_of_tendsto (Increasing.volume _) ?_
    filter_upwards [h, eventually_ge_atTop (4 * (2 ^ k * n))] with m hm hmn
    exact hm n hn hN k hk hmn
  have hinner : (n : ℝ) ≤ 2 ^ k * (n : ℝ) * r := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hkr
  refine hcross.trans (measureReal_mono ?_)
  rintro ω ⟨x, y, hx, hy, hxy⟩
  exact ⟨x, y, hx.trans_le hinner, hy, hxy⟩

end StatMech.ThreeState.SquareBox
