module

public import StatMech.CMR.Blue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
The exploration floor in the symmetric ±1 model is the product of an
overlap-site floor and a conditional blue-edge floor. At β = c / d,
the overlap penalty tends to 1/2 even at the maximum degree 2d.
-/
@[expose] public section
noncomputable section
open Filter Real
open scoped Topology
namespace StatMech.CMR

/-- Product of the two conditional lower bounds, with degree bound `k`. -/
def blueFloor (β : ℝ) (k : ℕ) : ℝ :=
  (1 - exp (-4 * β)) / 2 / (1 + (cosh (4 * β) / cosh (2 * β)) ^ k)

theorem blueFloor_mem (β : ℝ) (hβ : 0 ≤ β) (k : ℕ) :
    blueFloor β k ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ 1 - exp (-4 * β) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hp : 0 ≤ (cosh (4 * β) / cosh (2 * β)) ^ k :=
    pow_nonneg (div_nonneg (cosh_pos _).le (cosh_pos _).le) _
  unfold blueFloor
  refine ⟨by positivity, ?_⟩
  exact (div_le_self (by positivity) (le_add_of_nonneg_right hp)).trans
    (by linarith [exp_pos (-4 * β)])

theorem blueFloor_pos (β : ℝ) (hβ : 0 < β) (k : ℕ) : 0 < blueFloor β k := by
  have h : 0 < 1 - exp (-4 * β) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hp : 0 ≤ (cosh (4 * β) / cosh (2 * β)) ^ k :=
    pow_nonneg (div_nonneg (cosh_pos _).le (cosh_pos _).le) _
  unfold blueFloor
  positivity

theorem blueFloor_antitone (β : ℝ) (hβ : 0 ≤ β) : Antitone (blueFloor β) := by
  have h : 1 ≤ cosh (4 * β) / cosh (2 * β) := by
    rw [one_le_div (cosh_pos _), cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ 2 * β),
      abs_of_nonneg (by positivity : 0 ≤ 4 * β)]
    linarith
  have hnum : 0 ≤ 1 - exp (-4 * β) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  intro k l hkl
  exact div_le_div_of_nonneg_left (by positivity)
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (zero_le_one.trans h) _))
    (add_le_add_right (pow_le_pow_right₀ h hkl) _)

private theorem tendsto_scaled_at_zero {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * (f (d : ℝ)⁻¹ - f 0)) atTop (𝓝 a) := by
  have hinv : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  simpa [Function.comp_def] using hf.tendsto_slope_zero.comp hinv

private theorem cosh_pow_le (c : ℝ) (d : ℕ) :
    cosh (c / d) ^ (2 * d) ≤ exp (c ^ 2 / d) := by
  refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _).trans_eq ?_
  rw [← exp_nat_mul]
  congr 1
  by_cases hd : d = 0
  · simp [hd]
  push_cast
  field_simp

private theorem tendsto_cosh_pow (c : ℝ) :
    Tendsto (fun d : ℕ ↦ cosh (c / d) ^ (2 * d)) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ ↦ exp (c ^ 2 / d)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c ^ 2)).rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ one_le_pow₀ (one_le_cosh _)) (cosh_pow_le c)

private theorem tendsto_floor_denominator (c : ℝ) :
    Tendsto (fun d : ℕ ↦ 1 + (cosh (4 * (c / d)) / cosh (2 * (c / d))) ^ (2 * d)) atTop
      (𝓝 2) := by
  have h := (tendsto_cosh_pow (4 * c)).div (tendsto_cosh_pow (2 * c)) one_ne_zero
  simpa only [Pi.div_def, div_pow, mul_div_assoc, div_one, one_add_one_eq_two] using h.const_add 1

/-- The overlap lower bound is asymptotically unbiased. -/
theorem tendsto_labelFloor (c : ℝ) :
    Tendsto (fun d : ℕ ↦ 1 / (1 + (cosh (4 * (c / d)) / cosh (2 * (c / d))) ^ (2 * d)))
      atTop (𝓝 (1 / 2)) := by
  exact tendsto_const_nhds.div (tendsto_floor_denominator c) (by norm_num)

/-- For β = c / d and degree at most 2d, the site comparison has leading constant c. -/
theorem tendsto_mul_blueFloor (c : ℝ) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * blueFloor (c / d) (2 * d)) atTop (𝓝 c) := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 - exp (-4 * (c * x))) (4 * c) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul c).const_mul (-4)).exp.const_sub 1)
  have hnum := (tendsto_scaled_at_zero h).div_const 2
  simp only [mul_zero, exp_zero, sub_self, sub_zero] at hnum
  have hdiv := hnum.div (tendsto_floor_denominator c) (by norm_num)
  rw [show 4 * c / 2 / 2 = c by ring] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun d ↦ ?_)
  simp only [Pi.div_apply, blueFloor, div_eq_mul_inv, mul_assoc]

/-- In the normalization β = c / (2d), the rescaled floor tends to c / 2. -/
theorem tendsto_mul_blueFloor_half (c : ℝ) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * blueFloor (c / (2 * d)) (2 * d)) atTop (𝓝 (c / 2)) := by
  simpa only [div_div] using tendsto_mul_blueFloor (c / 2)

theorem eventually_le_blueFloor (C c : ℝ) (hc : C < c) :
    ∀ᶠ d : ℕ in atTop, C / d ≤ blueFloor (c / d) (2 * d) := by
  filter_upwards [(tendsto_mul_blueFloor c).eventually_const_lt hc, eventually_gt_atTop 0]
    with d h hd
  exact (div_le_iff₀' (Nat.cast_pos.mpr hd)).mpr h.le

private theorem cosh_ratio_pow_le (β : ℝ) (k : ℕ) :
    (cosh (4 * β) / cosh (2 * β)) ^ k ≤ exp (6 * k * β ^ 2) := by
  have h : cosh (4 * β) / cosh (2 * β) ≤ cosh (2 * β) ^ 3 := by
    rw [div_le_iff₀ (cosh_pos _), show 4 * β = 2 * (2 * β) by ring, cosh_two_mul]
    nlinarith [cosh_sq_sub_sinh_sq (2 * β), sq_nonneg (cosh (2 * β) ^ 2 - 1)]
  refine (pow_le_pow_left₀ (div_nonneg (cosh_pos _).le (cosh_pos _).le) h k).trans ?_
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _).trans_eq ?_
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring

/-- A rational lower bound for the exploration probability, uniform over graphs of degree ≤ k. -/
theorem blueFloor_lower_bound (β : ℝ) (hβ : 0 ≤ β) (k : ℕ) :
    β * (1 - 3 * k * β ^ 2) / (1 + 4 * β) ≤ blueFloor β k := by
  have hnum : 4 * β / (1 + 4 * β) ≤ 1 - exp (-4 * β) := by
    rw [neg_mul, exp_neg]
    have he := (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (add_one_le_exp (4 * β))
    refine le_trans ?_ (sub_le_sub_left he 1)
    rw [add_comm (4 * β), ← one_div, one_sub_div (by positivity)]
    simp
  by_cases hy : 6 * (k : ℝ) * β ^ 2 < 2
  · have hpos : 0 < 2 - 6 * (k : ℝ) * β ^ 2 := sub_pos.mpr hy
    have hbound := (cosh_ratio_pow_le β k).trans
      (exp_le_two_add_div_two_sub (by positivity) hy)
    calc
      _ = (4 * β / (1 + 4 * β)) / 2 / (4 / (2 - 6 * k * β ^ 2)) := by
        rw [div_div_eq_mul_div]
        ring
      _ ≤ blueFloor β k := by
        apply div_le_div₀ (div_nonneg (le_trans (by positivity) hnum) (by norm_num))
          (div_le_div_of_nonneg_right hnum (by norm_num))
          (add_pos_of_pos_of_nonneg zero_lt_one
            (pow_nonneg (div_nonneg (cosh_pos _).le (cosh_pos _).le) _))
        refine (add_le_add_right hbound 1).trans ?_
        field_simp
        linarith
  · refine le_trans ?_ (blueFloor_mem β hβ k).1
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)) (by positivity)

private theorem blueFloor_scale_lower_bound (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 0 < d) :
    c * (d - 6 * c ^ 2) / (d * (d + 4 * c)) ≤ blueFloor (c / d) (2 * d) := by
  refine le_trans ?_ (blueFloor_lower_bound _ (by positivity) _)
  push_cast
  field_simp
  linarith

/-- A sufficient dimension for the walk criterion with the sharper collision estimate. -/
theorem sharp_walk_le_blueFloor (d : ℕ) (hd : 768 ≤ d) :
    2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor (6 / d) (2 * d) := by
  have hD : (768 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (d : ℝ) ≤ 16 * ((d / 16 : ℕ) : ℝ) + 15 := by
    exact_mod_cast (show d ≤ 16 * (d / 16) + 15 by omega)
  have hpos : (0 : ℝ) < d := by linarith
  have hmpos : 0 < d / 16 := by omega
  refine le_trans ?_ (blueFloor_scale_lower_bound _ (by norm_num) d (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ (d : ℝ) - 216)]

/-- A sufficient dimension using only the coarse walk estimate. -/
theorem walk_le_blueFloor (d : ℕ) (hd : 262144 ≤ d) :
    2 / ((d / 16 : ℕ) : ℝ) ≤ blueFloor (128 / d) (2 * d) := by
  have hD : (262144 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (d : ℝ) ≤ 16 * ((d / 16 : ℕ) : ℝ) + 15 := by
    exact_mod_cast (show d ≤ 16 * (d / 16) + 15 by omega)
  have hpos : (0 : ℝ) < d := by linarith
  have hmpos : 0 < d / 16 := by omega
  refine le_trans ?_ (blueFloor_scale_lower_bound _ (by norm_num) d (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ (d : ℝ) - 98304)]

/-- The one-attempt comparison dominates the walk bound for 16 groups of ⌊d/16⌋ directions. -/
theorem eventually_walk_le_blueFloor :
    ∀ᶠ d : ℕ in atTop, 2 / ((d / 16 : ℕ) : ℝ) ≤ blueFloor (128 / d) (2 * d) :=
  (eventually_ge_atTop 262144).mono fun d hd ↦ walk_le_blueFloor d hd

end StatMech.CMR
