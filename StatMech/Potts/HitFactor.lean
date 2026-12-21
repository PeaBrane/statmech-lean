module

public import StatMech.Potts.BallScaling
public import StatMech.Potts.HitStages
import Mathlib.Algebra.BigOperators.Fin

/-!
# From single-mark comparisons to multi-block factorisation

The algebraic step in T6 §4.1, Lemma 1Q. We telescope before dividing, so only the
one-arm probabilities have to be strictly positive. The relative error is uniform
in the mesh after fixing the scale and may depend on the marked configuration.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox

private theorem scale_error {x y ε c : ℝ} (h : |x - y| ≤ ε * y) (hc : 0 ≤ c) :
    |x * c - y * c| ≤ ε * (y * c) := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hc

private theorem chain_error {x y z ε u : ℝ} (he : 0 ≤ ε)
    (h : |x - y| ≤ ε * y) (h' : |y - z| ≤ (u - 1) * z) :
    |x - z| ≤ (u * (1 + ε) - 1) * z := by
  have hy : y ≤ u * z := by linarith only [(le_abs_self _).trans h']
  calc
    _ ≤ |x - y| + |y - z| := abs_sub_le _ _ _
    _ ≤ ε * (u * z) + (u - 1) * z :=
      add_le_add (h.trans (mul_le_mul_of_nonneg_left hy he)) h'
    _ = _ := by ring

/-- Accumulate one relative error per mark, without cancelling intermediate stages. -/
theorem hitFactor_bound {H : ℕ → ℝ} {a ε : ℝ} (ha : 0 < a) (he : 0 ≤ ε)
    {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (h : ∀ i : Fin n, |H (i.val + 1) * b i - a * H i.val| ≤ ε * (a * H i.val)) :
    |a⁻¹ ^ n * H n - H 0 / ∏ i, b i| ≤ ((1 + ε) ^ n - 1) * (H 0 / ∏ i, b i) := by
  have raw : |H n * (∏ i, b i) - H 0 * a ^ n| ≤ ((1 + ε) ^ n - 1) * (H 0 * a ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let p := ∏ i : Fin n, b i.castSucc
      have hp : 0 < p := Finset.prod_pos fun i _ ↦ hb i.castSucc
      have h₀ := ih (b := fun i ↦ b i.castSucc) (fun i ↦ hb i.castSucc) (fun i ↦ h i.castSucc)
      have h₁ : |H (n + 1) * b (Fin.last n) * p - a * H n * p| ≤ ε * (a * H n * p) :=
        scale_error (h (Fin.last n)) hp.le
      rw [mul_comm a (H n), mul_right_comm (H n) a p] at h₁
      rw [Fin.prod_univ_castSucc, pow_succ, pow_succ, ← mul_assoc (H 0), mul_comm p,
        ← mul_assoc (H (n + 1))]
      exact chain_error he h₁ (scale_error h₀ ha.le)
  have hp : 0 < ∏ i, b i := Finset.prod_pos fun i _ ↦ hb i
  have hn := scale_error raw (inv_pos.mpr (mul_pos (pow_pos ha n) hp)).le
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_right _ _ hp.ne', mul_comm (H 0),
    mul_div_mul_left _ _ (pow_ne_zero n ha.ne'), div_eq_inv_mul, ← inv_pow] at hn
  exact hn

/-- Eliminate the local factor shared by the marked event and its one-arm calibration.
Only the calibration needs a lower bound relative to this factor. -/
theorem hitFactor_cancel {x y a b θ ε : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : |ε| ≤ 1 / 2) (hx : |x - θ * y| ≤ ε * (θ * y))
    (har : |a - θ * b| ≤ ε * (θ * b)) :
    |x * b - a * y| ≤ 4 * |ε| * (a * y) := by
  have hu : ε * (θ * b) ≤ |ε| * |θ * b| := (le_abs_self _).trans_eq (abs_mul _ _)
  have hv : |θ * b| ≤ 2 * a := by
    have h := abs_sub_abs_le_abs_sub (θ * b) a
    rw [abs_sub_comm (θ * b), abs_of_nonneg ha] at h
    linarith only [h, har, hu, mul_le_mul_of_nonneg_right he (abs_nonneg (θ * b))]
  have hw := mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))) hy
  have h₁ := scale_error hx hb
  have h₂ := scale_error har hy
  rw [mul_right_comm θ y b] at h₁
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (θ * b * y) _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only [hw]

namespace BallData

/-- Relative comparison when replacing just the next ball by its marked site. -/
def SingleMark (D : BallData) : Prop :=
  ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ᶠ t in approaching x,
      let r := fun i ↦ s i * D.ρ j
      let H := hitStage t.1 B t.2 r
      let a := euclideanArm (t.1 + 1 : ℝ)
      ∀ i : Fin n, |H (i.val + 1) * ballArm t.1 (r i) - a * H i.val| ≤ ε j * (a * H i.val)

/-- The two local comparisons of T6 Lemma 1Q(a) and T5 Lemma 1(b). The factor may
depend on the mark and the mesh, but must be the same in the two comparisons. -/
def LocalFactors (D : BallData) : Prop :=
  ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ᶠ t in approaching x,
      let r := fun i ↦ s i * D.ρ j
      let H := hitStage t.1 B t.2 r
      ∀ i : Fin n, ∃ θ : ℝ,
        |H (i.val + 1) - θ * H i.val| ≤ ε j * (θ * H i.val) ∧
        |euclideanArm (t.1 + 1 : ℝ) - θ * ballArm t.1 (r i)| ≤ ε j * (θ * ballArm t.1 (r i))

variable {D : BallData}

/-- Use the one-arm calibration at the very same scale as the marked comparison. -/
theorem LocalFactors.singleMark (h : D.LocalFactors) : D.SingleMark := by
  intro n B hB x hx s hs
  obtain ⟨ε, hε, ht⟩ := h B hB x hx s hs
  have he : Tendsto (fun j ↦ |ε j|) atTop (𝓝 0) := by simpa using hε.abs
  refine ⟨fun j ↦ 4 * |ε j|, by simpa using he.const_mul 4, ?_⟩
  filter_upwards [ht, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj hj'
  filter_upwards [hj] with t hti
  intro r H a i
  obtain ⟨θ, h₁, h₂⟩ := hti i
  exact hitFactor_cancel (hitStage_nonneg t.1 B t.2 r i.val)
    (euclideanArm_pos (t.1 + 1 : ℝ) (by positivity)).le (ballArm_nonneg t.1 (r i)) hj'.le h₁ h₂

/-- The factorisation field of `Estimates` follows from one comparison per mark.
The inner cutoff still depends on the outer radius index. -/
theorem SingleMark.factor (h : D.SingleMark) {n : ℕ} (B : Setoid (Fin n)) (hB : NoSingleton B)
    (x : Fin n → ℂ) (hx : Function.Injective x) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ᶠ t in approaching x,
      let v := ballRatio B (fun i ↦ s i * D.ρ j) t
      |pointRatio B t - v| ≤ δ j * v := by
  obtain ⟨ε, hε, ht⟩ := h B hB x hx s hs
  refine ⟨fun j ↦ (1 + |ε j|) ^ n - 1, ?_, ?_⟩
  · simpa using ((hε.abs.const_add 1).pow n).sub_const 1
  have hρ : ∀ᶠ j in atTop, 0 < D.ρ j := D.small.eventually self_mem_nhdsWithin
  filter_upwards [ht, hρ] with j hj hj'
  filter_upwards [hj] with t hti
  let r := fun i ↦ s i * D.ρ j
  have ha := euclideanArm_pos (t.1 + 1 : ℝ) (by positivity)
  have hb (i) := ballArm_pos t.1 (r i) (mul_pos (hs i) hj')
  have he := hitFactor_bound (H := hitStage t.1 B t.2 r) ha (abs_nonneg (ε j)) hb fun i ↦
    (hti i).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg ha.le (hitStage_nonneg _ _ _ _ _)))
  rw [hitStage_zero, hitStage_all] at he
  exact he

end BallData
end StatMech.ThreeState.SquareBox
