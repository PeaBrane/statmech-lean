module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic choice of the exploration threshold in §§4 and 7. The side length
`L = 2n + 1` and the dimension determine a common bound for every environment. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace StatMech.RandomCurrent.GGR

/-- The threshold giving unit contribution from the exceptional explorations. -/
def threshold (d : ℕ) (L : ℝ) : ℝ :=
  √((3 * d * log L + log (4 * (d : ℝ) ^ 2)) / 2)

/-- Bound for the expected number of two-arm edges times the density. -/
def edgeBound (d : ℕ) (L : ℝ) : ℝ :=
  2 * d * threshold d L * L ^ d / √L + 1

variable {d : ℕ} {L : ℝ}

theorem threshold_pos (hd : 0 < d) (hL : 1 ≤ L) : 0 < threshold d L := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := log_nonneg hL
  have h2 := log_pos (show 1 < 4 * (d : ℝ) ^ 2 by nlinarith)
  unfold threshold
  positivity

theorem threshold_exact (hd : 0 < d) (hL : 1 ≤ L) :
    4 * (d : ℝ) ^ 2 * (L ^ d) ^ 3 * exp (-2 * threshold d L ^ 2) = 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 4 * (d : ℝ) ^ 2 * (L ^ d) ^ 3 := by positivity
  have hlog : log (4 * (d : ℝ) ^ 2 * (L ^ d) ^ 3) =
      3 * d * log L + log (4 * (d : ℝ) ^ 2) := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  have hn : 0 ≤ log (4 * (d : ℝ) ^ 2 * (L ^ d) ^ 3) := by
    rw [hlog]
    exact add_nonneg (mul_nonneg (by positivity) (log_nonneg hL))
      (log_nonneg (show 1 ≤ 4 * (d : ℝ) ^ 2 by nlinarith))
  rw [threshold, ← hlog, sq_sqrt (by positivity)]
  rw [show ∀ x : ℝ, -2 * (x / 2) = -x from fun x ↦ by ring, exp_neg, exp_log hp,
    mul_inv_cancel₀ hp.ne']

/-- Optimization under only the volume and boundary cardinality bounds. The estimate
applies to either the spin environment or the parity environment. -/
theorem optimized_bound (hd : 0 < d) (hL : 1 ≤ L) {m v N : ℕ}
    (hm : (m : ℝ) ≤ d * L ^ d) (hv : (v : ℝ) ≤ L ^ d)
    (hN : (N : ℝ) ≤ 2 * d * L ^ (d - 1)) :
    threshold d L * √(2 * (m : ℝ) * N) +
      4 * v * (m : ℝ) ^ 2 * exp (-2 * threshold d L ^ 2) ≤ edgeBound d L := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht := threshold_pos hd hL
  have hs : √(2 * (m : ℝ) * N) ≤ 2 * d * L ^ d / √L := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 2 * ((d : ℝ) * L ^ d) * (2 * d * L ^ (d - 1)) := by gcongr
      _ = _ := by
        rw [div_pow, sq_sqrt hp.le, pow_sub₀ _ hp.ne' hd]
        field_simp
        simp
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hs ht.le).trans_eq ?_
    ring
  · refine le_trans ?_ (threshold_exact hd hL).le
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    calc
      _ ≤ 4 * L ^ d * (d * L ^ d : ℝ) ^ 2 := by gcongr
      _ = _ := by ring

/-- The logarithmic penalty disappears in a volume average. -/
theorem threshold_div_sqrt_tendsto (d : ℕ) :
    Tendsto (fun L : ℝ ↦ threshold d L / √L) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun L : ℝ ↦ log L / L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₂ : Tendsto (fun L : ℝ ↦ log (4 * (d : ℝ) ^ 2) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (((h₁.const_mul (3 * (d : ℝ))).add h₂).div_const 2).sqrt
  simp only [mul_zero, zero_add, zero_div, sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [threshold, ← sqrt_div' _ hL]
  congr 1
  ring

theorem edgeBound_div_volume_tendsto (hd : 0 < d) :
    Tendsto (fun L : ℝ ↦ edgeBound d L / L ^ d) atTop (𝓝 0) := by
  have h₁ := (threshold_div_sqrt_tendsto d).const_mul (2 * (d : ℝ))
  have h₂ : Tendsto (fun L : ℝ ↦ 1 / L ^ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hd.ne')
  have h := h₁.add h₂
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [edgeBound, add_div]
  field_simp

/-- The two-arm count per unit volume vanishes along arbitrary diverging box sizes.
The constant accommodates a fixed inverse density and the factor from spin coloring. -/
theorem edge_average_tendsto {α : Type*} {l : Filter α} {side count : α → ℝ}
    (hd : 0 < d) (hside : Tendsto side l atTop) (C : ℝ)
    (h : ∀ᶠ i in l, 0 ≤ count i ∧ count i ≤ C * edgeBound d (side i)) :
    Tendsto (fun i ↦ count i / side i ^ d) l (𝓝 0) := by
  have hu := ((edgeBound_div_volume_tendsto hd).comp hside).const_mul C
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h, hside.eventually (eventually_ge_atTop 0)] with i hi hL
    exact div_nonneg hi.1 (pow_nonneg hL d)
  · filter_upwards [h, hside.eventually (eventually_ge_atTop 0)] with i hi hL
    simpa only [Function.comp_apply, mul_div_assoc] using
      div_le_div_of_nonneg_right hi.2 (pow_nonneg hL d)

end StatMech.RandomCurrent.GGR
