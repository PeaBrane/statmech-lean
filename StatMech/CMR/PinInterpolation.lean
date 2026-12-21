module

public import StatMech.CMR.ForcingCost
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interpolating the probability of future pins

Tilt a finite measure by the exponential of a fixed observable. The log derivative of an
event probability is the difference of the conditional and unconditional means of that
observable. A single application of the mean value theorem compares the two endpoints.
Zero weights allow restriction to an arbitrary history.
-/
@[expose] public section
noncomputable section
open Classical Finset Real

namespace StatMech.CMR.SequentialForcing

variable {Ω : Type*} [Fintype Ω]

/-- Unnormalized mass of an event under the exponential tilt. -/
def tiltZ (w g : Ω → ℝ) (P : Ω → Prop) (s : ℝ) : ℝ :=
  ∑ ω, if P ω then w ω * exp (s * g ω) else 0

/-- Mean of the slope under the tilt restricted to an event. -/
def tiltMean (w g : Ω → ℝ) (P : Ω → Prop) (s : ℝ) : ℝ :=
  (∑ ω, if P ω then w ω * exp (s * g ω) * g ω else 0) / tiltZ w g P s

variable {w g : Ω → ℝ} {P : Ω → Prop} {B R : ℝ}

theorem tiltZ_nonneg (hw : ∀ ω, 0 ≤ w ω) (g : Ω → ℝ) (P : Ω → Prop) (s : ℝ) :
    0 ≤ tiltZ w g P s := by
  refine sum_nonneg fun ω _ ↦ ?_
  split
  · exact mul_nonneg (hw ω) (exp_pos _).le
  exact le_rfl

theorem tiltZ_pos (hw : ∀ ω, 0 ≤ w ω) (hp : ∃ ω, P ω ∧ 0 < w ω) (g : Ω → ℝ) (s : ℝ) :
    0 < tiltZ w g P s := by
  obtain ⟨ω, hω, hwω⟩ := hp
  refine sum_pos' (fun x _ ↦ ?_) ⟨ω, mem_univ _, ?_⟩
  · split
    · exact mul_nonneg (hw x) (exp_pos _).le
    exact le_rfl
  rw [ite_eq_left hω]
  exact mul_pos hwω (exp_pos _)

/-- The derivative is the mean slope on the same event, with the same tilt. -/
theorem hasDerivAt_log_tiltZ {s : ℝ} (hz : tiltZ w g P s ≠ 0) :
    HasDerivAt (fun t ↦ log (tiltZ w g P t)) (tiltMean w g P s) s := by
  unfold tiltMean
  refine HasDerivAt.log ?_ hz
  unfold tiltZ
  apply HasDerivAt.fun_sum
  intro ω _
  by_cases hω : P ω
  · simp only [ite_eq_left hω, mul_assoc]
    exact ((hasDerivAt_mul_const (x := s) (g ω)).exp).const_mul (w ω)
  simp only [ite_eq_right hω]
  exact hasDerivAt_const s (0 : ℝ)

/-- A single intermediate field realizes the exact endpoint probability comparison. -/
theorem exists_tiltRatio_eq (hw : ∀ ω, 0 ≤ w ω) (g : Ω → ℝ) (P : Ω → Prop) :
    ∃ s ∈ Set.Ioo (-1 : ℝ) 1,
      tiltZ w g P 1 / tiltZ w g (fun _ ↦ True) 1 =
        exp (2 * (tiltMean w g P s - tiltMean w g (fun _ ↦ True) s)) *
          (tiltZ w g P (-1) / tiltZ w g (fun _ ↦ True) (-1)) := by
  by_cases hp : ∃ ω, P ω ∧ 0 < w ω
  · have hP := tiltZ_pos hw hp g
    obtain ⟨ω, _, hω⟩ := hp
    have hT := tiltZ_pos (P := fun _ ↦ True) hw ⟨ω, trivial, hω⟩ g
    let f (s : ℝ) := log (tiltZ w g P s) - log (tiltZ w g (fun _ ↦ True) s)
    let d (s : ℝ) := tiltMean w g P s - tiltMean w g (fun _ ↦ True) s
    have hd (s : ℝ) : HasDerivAt f (d s) s :=
      (hasDerivAt_log_tiltZ (hP s).ne').sub (hasDerivAt_log_tiltZ (hT s).ne')
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f d (show (-1 : ℝ) < 1 by norm_num)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    have he' : f 1 = 2 * d s + f (-1) := by linarith only [he]
    have hf (t : ℝ) : exp (f t) = tiltZ w g P t / tiltZ w g (fun _ ↦ True) t := by
      unfold f
      rw [exp_sub, exp_log (hP t), exp_log (hT t)]
    exact ⟨s, hs, by rw [← hf 1, ← hf (-1), he', exp_add]⟩
  have hz (s : ℝ) : tiltZ w g P s = 0 := by
    refine sum_eq_zero fun ω _ ↦ ?_
    split
    next h =>
      have hwω := le_antisymm (le_of_not_gt (fun h' ↦ hp ⟨ω, h, h'⟩)) (hw ω)
      rw [hwω, zero_mul]
    rfl
  exact ⟨0, by constructor <;> norm_num, by simp [hz]⟩

/-- A uniform bound on the mean response bounds the ratio of event probabilities. -/
theorem tiltRatio_le (hw : ∀ ω, 0 ≤ w ω)
    (hb : ∀ s ∈ Set.Icc (-1 : ℝ) 1, tiltMean w g P s - tiltMean w g (fun _ ↦ True) s ≤ B) :
    tiltZ w g P 1 / tiltZ w g (fun _ ↦ True) 1 ≤
      exp (2 * B) * (tiltZ w g P (-1) / tiltZ w g (fun _ ↦ True) (-1)) := by
  obtain ⟨s, hs, he⟩ := exists_tiltRatio_eq hw g P
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le, hs.2.le⟩) zero_le_two))
    (div_nonneg (tiltZ_nonneg hw _ _ _) (tiltZ_nonneg hw _ _ _))

theorem abs_tiltMean_le (hw : ∀ ω, 0 ≤ w ω) (hg : ∀ ω, |g ω| ≤ R) (hR : 0 ≤ R)
    (P : Ω → Prop) (s : ℝ) : |tiltMean w g P s| ≤ R := by
  unfold tiltMean
  rcases (tiltZ_nonneg hw g P s).eq_or_lt with hz | hz
  · simpa [← hz] using hR
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm R, tiltZ, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ ↦ ?_)
  by_cases hω : P ω
  · have hn := mul_nonneg (hw ω) (exp_pos (s * g ω)).le
    rw [ite_eq_left hω, ite_eq_left hω, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hg ω) hn
  simp [hω]

/-- A coarse bound which requires no sign or monotonicity of the response. -/
theorem tiltMean_sub_le (hw : ∀ ω, 0 ≤ w ω) (hg : ∀ ω, |g ω| ≤ R) (hR : 0 ≤ R) (s : ℝ) :
    tiltMean w g P s - tiltMean w g (fun _ ↦ True) s ≤ 2 * R := by
  linarith only [(abs_le.mp (abs_tiltMean_le hw hg hR P s)).2,
    (abs_le.mp (abs_tiltMean_le hw hg hR (fun _ ↦ True) s)).1]

/-- Cancel the global normalization before comparing the two branches of a history. -/
theorem conditionalPins_eq_mass {E : Type*} [Fintype E] (μ : Weight (Finset E))
    (A : Finset E) (l : List E) (H : Finset E → Prop) :
    conditionalPins μ A l H =
      (∑ X, if H X ∧ (∀ j ∈ l, j ∈ A → j ∈ X) then μ.mass X else 0) /
        (∑ X, if H X then μ.mass X else 0) := by
  have he (Q : Finset E → Prop) :
      Reveal.event μ Q = (∑ X, if Q X then μ.mass X else 0) / μ.total := by
    simp [Reveal.event, Weight.expect, div_eq_inv_mul]
  rw [conditionalPins, Reveal.joint, he, he, div_div_div_cancel_right₀ μ.total_pos.ne']
  congr 1
  refine sum_congr rfl fun X _ ↦ ?_
  split_ifs <;> rfl

end StatMech.CMR.SequentialForcing
