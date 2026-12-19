module

public import StatMech.RandomCurrent.GGRBound
public import StatMech.RandomCurrent.ExplorationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Application of the logarithmic scale estimate to the GGR exploration. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.GGR

variable {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) (I : Finset E) (D : Finset V) (p : Set.Icc (0 : ℝ) 1)
    (μ : E → Weight Bool) (hμ : ∀ e ∈ I, μ e = Weight.bernoulli p)
    (S : Finset V) (hS : ∀ e ∈ I, G.src e ∈ S ∧ G.dst e ∈ S) {d : ℕ} {L : ℝ}

include hμ hS in
/-- Fixed-environment estimate in a box of side length `L`. Even if the environment
has many boundary sites, it suffices to count the clusters touching the active bonds. -/
theorem expect_twoArm_box_le (N : ℕ)
    (hN : ∀ b, 0 < (Weight.product μ).prob b → (active G I D (bonds univ b)).card ≤ N)
    (hp : 0 < p.val) (hd : 0 < d) (hL : 1 ≤ L)
    (hm : (I.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
    (hn : (N : ℝ) ≤ 2 * d * L ^ (d - 1)) :
    (Weight.product μ).expect (fun b ↦ ((twoArm G I D (bonds univ b)).card : ℝ)) ≤
      1 / p.val * edgeBound d L := by
  refine (expect_twoArm_le G I D p μ hμ S hS N hN (threshold_pos hd hL) hp).trans ?_
  exact mul_le_mul_of_nonneg_left (optimized_bound hd hL hm hv hn) (by positivity)

include hμ hS in
/-- The case where the designated set already has boundary order, as in §4. -/
theorem expect_twoArm_boundary_le (hp : 0 < p.val) (hd : 0 < d) (hL : 1 ≤ L)
    (hm : (I.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
    (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1)) :
    (Weight.product μ).expect (fun b ↦ ((twoArm G I D (bonds univ b)).card : ℝ)) ≤
      1 / p.val * edgeBound d L :=
  expect_twoArm_box_le G I D p μ hμ S hS D.card (fun _ _ ↦ card_active_le G I D _)
    hp hd hL hm hv hn

open Real

/-- Uniform constant in the normalized bound for boxes of radius at least two. -/
def edgeConstant (d : ℕ) : ℝ :=
  2 * d * √((9 * d + log (4 * (d : ℝ) ^ 2) / log 2) / 2) + 1 / √(log 2)

theorem edgeConstant_pos (d : ℕ) : 0 < edgeConstant d := by
  have h := log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold edgeConstant
  positivity

private theorem threshold_radius_le (hd : 0 < d) {n : ℝ} (hn : 2 ≤ n) :
    threshold d (2 * n + 1) ≤ √((9 * d + log (4 * (d : ℝ) ^ 2) / log 2) / 2) * √(log n) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ := log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₂n := log_le_log (show (0 : ℝ) < 2 by norm_num) hn
  have hlog : 0 ≤ log (4 * (d : ℝ) ^ 2) := log_nonneg (by nlinarith)
  have h₁ : log (2 * n + 1) ≤ 3 * log n := by
    have hpow : 2 * n + 1 ≤ n ^ 3 := by nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hn)]
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (show 0 < 2 * n + 1 by linarith) hpow
  have h₃ : log (4 * (d : ℝ) ^ 2) ≤ log (4 * (d : ℝ) ^ 2) / log 2 * log n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂n
      (div_nonneg hlog h₂.le))
    rw [div_mul_cancel₀ _ h₂.ne']
  rw [threshold, ← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d)]

/-- The normalized two-arm estimate in the radius variable of §§4 and 7. -/
theorem edgeBound_radius_le (hd : 0 < d) {n : ℝ} (hn : 2 ≤ n) :
    edgeBound d (2 * n + 1) / (2 * n + 1) ^ d ≤ edgeConstant d * √(log n / n) := by
  have hp : 0 < n := by linarith
  have hL : 1 ≤ 2 * n + 1 := by linarith
  have h₂ := log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₂n := log_le_log (show (0 : ℝ) < 2 by norm_num) hn
  have hln := h₂.trans_le h₂n
  have hs : √n ≤ (2 * n + 1) ^ d := by
    calc
      _ ≤ n := sqrt_le_self_iff.mpr (Or.inr (by linarith))
      _ ≤ 2 * n + 1 := by linarith
      _ ≤ _ := le_self_pow₀ hL hd.ne'
  rw [edgeBound, add_div, edgeConstant, add_mul, sqrt_div' _ hp.le]
  apply add_le_add
  · rw [div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
    calc
      _ ≤ 2 * d * (√((9 * d + log (4 * (d : ℝ) ^ 2) / log 2) / 2) * √(log n)) / √n := by
        gcongr
        · exact threshold_radius_le hd hn
        · linarith
      _ = _ := by ring
  · calc
      _ ≤ 1 / √n := by gcongr
      _ = 1 / √(log 2) * (√(log 2) / √n) := by field_simp
      _ ≤ _ := by gcongr

/-- Averaging over the edges parallel to a fixed axis costs a factor at most two. -/
theorem edgeBound_direction_le (hd : 0 < d) {n : ℝ} (hn : 2 ≤ n) :
    edgeBound d (2 * n + 1) / (2 * n * (2 * n + 1) ^ (d - 1)) ≤
      2 * edgeConstant d * √(log n / n) := by
  have hp : 0 < n := by linarith
  have hc := edgeConstant_pos d
  have hv : (2 * n + 1) ^ d ≤ 2 * (2 * n * (2 * n + 1) ^ (d - 1)) := by
    rw [← mul_assoc, ← pow_sub_mul_pow (2 * n + 1) hd, pow_one, mul_comm (_ ^ _)]
    gcongr
    linarith
  rw [div_le_iff₀ (by positivity)]
  refine (div_le_iff₀ (by positivity)).mp (edgeBound_radius_le hd hn) |>.trans ?_
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  ring

end StatMech.RandomCurrent.GGR
