module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar inequalities for the separation inequality

Hölder's inequality for finite sums of products of powers, the inequality between the weights of
the contraction terms, and the centered logarithmic moment generating function `I` of a cluster
color.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Separation

/-- Hölder's inequality for several factors with exponents that sum to one. -/
theorem sum_prod_rpow_le {ι κ : Type*} (s : Finset ι) (k : Finset κ) {p : κ → ℝ}
    (hp : ∀ j ∈ k, 0 < p j) (hp₁ : ∑ j ∈ k, p j = 1) {f : κ → ι → ℝ}
    (hf : ∀ j ∈ k, ∀ i ∈ s, 0 ≤ f j i) :
    ∑ i ∈ s, ∏ j ∈ k, f j i ^ p j ≤ ∏ j ∈ k, (∑ i ∈ s, f j i) ^ p j := by
  have hF : ∀ j ∈ k, 0 ≤ ∑ i ∈ s, f j i := fun j hj ↦ sum_nonneg fun i hi ↦ hf j hj i hi
  by_cases h : ∃ j ∈ k, ∑ i ∈ s, f j i = 0
  · obtain ⟨j, hj, h⟩ := h
    have hz : ∀ i ∈ s, f j i = 0 := (sum_eq_zero_iff_of_nonneg fun i hi ↦ hf j hj i hi).mp h
    rw [sum_eq_zero fun i hi ↦ prod_eq_zero hj (by rw [hz i hi, zero_rpow (hp j hj).ne'])]
    exact prod_nonneg fun j hj ↦ rpow_nonneg (hF j hj) _
  · push Not at h
    have hpos : ∀ j ∈ k, 0 < ∑ i ∈ s, f j i := fun j hj ↦ (hF j hj).lt_of_ne' (h j hj)
    have hP : 0 < ∏ j ∈ k, (∑ i ∈ s, f j i) ^ p j :=
      prod_pos fun j hj ↦ rpow_pos_of_pos (hpos j hj) _
    rw [← div_le_one hP, sum_div]
    calc _ = ∑ i ∈ s, ∏ j ∈ k, (f j i / ∑ i ∈ s, f j i) ^ p j := by
          refine sum_congr rfl fun i hi ↦ ?_
          rw [← prod_div_distrib]
          exact prod_congr rfl fun j hj ↦ (div_rpow (hf j hj i hi) (hF j hj) _).symm
      _ ≤ ∑ i ∈ s, ∑ j ∈ k, p j * (f j i / ∑ i ∈ s, f j i) :=
          sum_le_sum fun i hi ↦ geom_mean_le_arith_mean_weighted _ _ _ (fun j hj ↦ (hp j hj).le)
            hp₁ fun j hj ↦ div_nonneg (hf j hj i hi) (hF j hj)
      _ = 1 := by
          rw [sum_comm, ← hp₁]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [← mul_sum, ← sum_div, div_self (h j hj), mul_one]

/-- The two parts of a sum are combined. The left sides are split in the same proportion. -/
theorem split_step {A p a θ : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (ha : 0 < a) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    {e r₀ r₁ r : Fin 4 → ℝ} (he : ∀ j, 0 < e j) (hsum : ∑ j, e j = 1 + a)
    (hr₀ : ∀ j, 0 ≤ r₀ j) (hr₁ : ∀ j, 0 ≤ r₁ j) (hr : ∀ j, r₀ j + r₁ j ≤ r j)
    (i₀ : (1 - θ) * A * ((1 - θ) * p) ^ a ≤ ∏ j, r₀ j ^ e j)
    (i₁ : θ * A * (θ * p) ^ a ≤ ∏ j, r₁ j ^ e j) :
    A * p ^ a ≤ ∏ j, r j ^ e j := by
  have hN : 0 < 1 + a := by linarith
  have hX : 0 ≤ A * p ^ a := mul_nonneg hA (rpow_nonneg hp a)
  have scale : ∀ c, 0 ≤ c → c * A * (c * p) ^ a = c ^ (1 + a) * (A * p ^ a) := by
    intro c hc
    rw [mul_rpow hc hp, rpow_add_of_nonneg hc zero_le_one ha.le, rpow_one]
    ring
  have root : ∀ c, 0 ≤ c → ∀ u : Fin 4 → ℝ, (∀ j, 0 ≤ u j) →
      c * A * (c * p) ^ a ≤ ∏ j, u j ^ e j →
      c * (A * p ^ a) ^ (1 + a)⁻¹ ≤ ∏ j, u j ^ (e j / (1 + a)) := by
    intro c hc u hu h
    rw [scale c hc] at h
    have := rpow_le_rpow (mul_nonneg (rpow_nonneg hc _) hX) h (inv_nonneg.mpr hN.le)
    rw [mul_rpow (rpow_nonneg hc _) hX, rpow_rpow_inv hc hN.ne',
      ← Real.finsetProd_rpow _ _ fun j _ ↦ rpow_nonneg (hu j) _] at this
    refine this.trans_eq (prod_congr rfl fun j _ ↦ ?_)
    rw [← rpow_mul (hu j), div_eq_mul_inv]
  have hH := sum_prod_rpow_le (univ : Finset (Fin 2)) (univ : Finset (Fin 4))
    (p := fun j ↦ e j / (1 + a)) (f := fun j ↦ ![r₀ j, r₁ j]) (fun j _ ↦ div_pos (he j) hN)
    (by rw [← sum_div, hsum, div_self hN.ne']) (fun j _ i _ ↦ by
      fin_cases i
      · exact hr₀ j
      · exact hr₁ j)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hH
  have hrn : ∀ j, 0 ≤ r j := fun j ↦ (add_nonneg (hr₀ j) (hr₁ j)).trans (hr j)
  have key : (A * p ^ a) ^ (1 + a)⁻¹ ≤ ∏ j, r j ^ (e j / (1 + a)) := by
    calc _ = (1 - θ) * (A * p ^ a) ^ (1 + a)⁻¹ + θ * (A * p ^ a) ^ (1 + a)⁻¹ := by ring
      _ ≤ _ := add_le_add (root _ (by linarith) r₀ hr₀ i₀) (root _ h₀ r₁ hr₁ i₁)
      _ ≤ _ := hH
      _ ≤ _ := prod_le_prod₀ (fun j _ ↦ rpow_nonneg (add_nonneg (hr₀ j) (hr₁ j)) _) fun j _ ↦
        rpow_le_rpow (add_nonneg (hr₀ j) (hr₁ j)) (hr j) (div_pos (he j) hN).le
  have := rpow_le_rpow (rpow_nonneg hX _) key hN.le
  rw [rpow_inv_rpow hX hN.ne', ← Real.finsetProd_rpow _ _ fun j _ ↦ rpow_nonneg (hrn j) _] at this
  refine this.trans_eq (prod_congr rfl fun j _ ↦ ?_)
  rw [← rpow_mul (hrn j), div_mul_cancel₀ _ hN.ne']

/-! ## The weights of the contraction terms -/

/-- A supporting line of the convex function `c / (c - exp z)`. -/
private theorem tangent_le {c z z₀ : ℝ} (hc : 0 < c) (hz : exp z < c) (hz₀ : exp z₀ < c) :
    c / (c - exp z₀) + c * exp z₀ / (c - exp z₀) ^ 2 * (z - z₀) ≤ c / (c - exp z) := by
  have h₁ : 0 < c - exp z := sub_pos.mpr hz
  have h₂ : 0 < c - exp z₀ := sub_pos.mpr hz₀
  have he : exp z₀ * (z - z₀) ≤ exp z - exp z₀ := by
    have h := add_one_le_exp (z - z₀)
    have : exp z = exp z₀ * exp (z - z₀) := by rw [← exp_add]; ring_nf
    rw [this]
    nlinarith [exp_pos z₀]
  calc _ = c / (c - exp z₀) + c / (c - exp z₀) ^ 2 * (exp z₀ * (z - z₀)) := by ring
    _ ≤ c / (c - exp z₀) + c / (c - exp z₀) ^ 2 * (exp z - exp z₀) := by
      gcongr
    _ ≤ _ := by
      rw [← sub_nonneg]
      have : c / (c - exp z) - (c / (c - exp z₀) + c / (c - exp z₀) ^ 2 * (exp z - exp z₀)) =
          c * (exp z - exp z₀) ^ 2 / ((c - exp z) * (c - exp z₀) ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity

/-- The inequality between the weights of the contraction terms. -/
theorem weights_le {t w x : ℝ} (ht : 0 < t) (ht₁ : 100 * t ≤ 1) (hw : 0 < w) (hx : 0 ≤ x)
    (hxw : exp x ≤ 1 + w) :
    w * (1 + w - exp x) ^ ((t + 5 * t ^ 2) / 10) ≤
      (1 + w - exp (t * x)) ^ (3 / 5 : ℝ) * (1 + w - exp (-(t * x))) ^ (2 / 5 : ℝ) *
        (1 + w - exp (-x)) ^ ((t - 5 * t ^ 2) / 10) * w ^ (t ^ 2) := by
  have ha : 0 < (t + 5 * t ^ 2) / 10 := by positivity
  have hb : 0 < (t - 5 * t ^ 2) / 10 := by nlinarith
  have hle : ∀ y ≤ x, 0 ≤ 1 + w - exp y := fun y hy ↦
    sub_nonneg.mpr ((exp_le_exp.mpr hy).trans hxw)
  have htx : t * x ≤ x := by nlinarith
  have htx₀ : 0 ≤ t * x := mul_nonneg ht.le hx
  rcases hxw.eq_or_lt with h | h
  · have h₁ := hle _ htx
    have h₂ := hle (-(t * x)) (by linarith)
    have h₃ := hle (-x) (by linarith)
    rw [← h, sub_self, zero_rpow ha.ne', mul_zero, h]
    positivity
  have hlt : ∀ y ≤ x, 0 < 1 + w - exp y := fun y hy ↦
    sub_pos.mpr ((exp_le_exp.mpr hy).trans_lt h)
  -- Take logarithms, and compare the derivatives in `x`.
  let g : ℝ → ℝ := fun y ↦ log (1 + w - exp y)
  let F : ℝ → ℝ := fun z ↦ 3 / 5 * g (t * z) + 2 / 5 * g (-(t * z)) +
    (t - 5 * t ^ 2) / 10 * g (-z) - (t + 5 * t ^ 2) / 10 * g z
  have hg : ∀ y ≤ x, HasDerivAt g (1 - (1 + w) / (1 + w - exp y)) y := by
    intro y hy
    have h' := (((hasDerivAt_exp y).const_sub (1 + w)).log (hlt y hy).ne')
    convert h' using 1
    have := (hlt y hy).ne'
    field_simp
    ring
  have hF : ∀ z, 0 ≤ z → z ≤ x → HasDerivAt F
      (3 / 5 * ((1 - (1 + w) / (1 + w - exp (t * z))) * t) +
        2 / 5 * ((1 - (1 + w) / (1 + w - exp (-(t * z)))) * -t) +
        (t - 5 * t ^ 2) / 10 * ((1 - (1 + w) / (1 + w - exp (-z))) * -1) -
        (t + 5 * t ^ 2) / 10 * (1 - (1 + w) / (1 + w - exp z))) z := by
    intro z hz hzx
    have ht' : t * z ≤ x := by nlinarith
    have d₁ : HasDerivAt (fun z ↦ t * z) t z := by simpa using (hasDerivAt_id z).const_mul t
    have d₂ : HasDerivAt (fun z ↦ -(t * z)) (-t) z := d₁.neg
    have d₃ : HasDerivAt (fun z : ℝ ↦ -z) (-1) z := hasDerivAt_neg z
    exact ((((hg _ ht').comp z d₁).const_mul _).add
      (((hg _ (by nlinarith : -(t * z) ≤ x)).comp z d₂).const_mul _)).add
      (((hg _ (by linarith : -z ≤ x)).comp z d₃).const_mul _) |>.sub ((hg z hzx).const_mul _)
  have hmono : MonotoneOn F (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun z hz ↦ (hF z hz.1 hz.2).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hF z (interior_subset hz).1 (interior_subset hz).2).hasDerivWithinAt)
      fun z hz ↦ ?_
    obtain ⟨hz₀, hzx⟩ := interior_subset hz
    have hc : 0 < 1 + w := by linarith
    have ht' : t * z ≤ x := by nlinarith
    have hl : ∀ y ≤ x, exp y < 1 + w := fun y hy ↦ sub_pos.mp (hlt y hy)
    have t₁ := tangent_le hc (hl z hzx) (hl _ ht')
    have t₂ := tangent_le hc (hl (-z) (by linarith)) (hl _ ht')
    have t₃ := tangent_le hc (hl (-(t * z)) (by nlinarith)) (hl _ ht')
    have m₁ := mul_le_mul_of_nonneg_left t₁ ha.le
    have m₂ := mul_le_mul_of_nonneg_left t₂ hb.le
    have m₃ := mul_le_mul_of_nonneg_left t₃ (by positivity : 0 ≤ 2 / 5 * t)
    linear_combination m₁ + m₂ + m₃
  have h₀ : F 0 ≤ F x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hw' : 1 + w - exp 0 = w := by rw [exp_zero]; ring
  have hF₀ : F 0 = (1 - t ^ 2) * log w := by
    simp only [F, g, mul_zero, neg_zero, hw']
    ring
  rw [hF₀] at h₀
  have p₀ := hlt x le_rfl
  have p₁ := hlt _ htx
  have p₂ := hlt (-(t * x)) (by linarith)
  have p₃ := hlt (-x) (by linarith)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hw.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow p₀, log_rpow p₁, log_rpow p₂, log_rpow p₃,
    log_rpow hw]
  simp only [F, g] at h₀
  linarith

/-! ## The color of one cluster -/

/-- The logarithm of the centered moment generating function of a color that is active with
probability `1 / q`. -/
def colorLog (q x : ℝ) : ℝ := log ((q - 1 + exp x) / q) - x / q

variable {q : ℝ}

theorem exp_colorLog (hq : 1 ≤ q) (x : ℝ) :
    q * exp (colorLog q x) = (q - 1 + exp x) * exp (-(x / q)) := by
  have hq₀ : 0 < q := by linarith
  have : 0 < q - 1 + exp x := by linarith [exp_pos x]
  rw [colorLog, sub_eq_add_neg, exp_add, exp_log (by positivity)]
  field_simp

@[simp] theorem colorLog_zero (hq : 1 ≤ q) : colorLog q 0 = 0 := by
  have hq₀ : q ≠ 0 := by linarith
  simp [colorLog, hq₀]

theorem hasDerivAt_colorLog (hq : 1 ≤ q) (x : ℝ) :
    HasDerivAt (colorLog q) (exp x / (q - 1 + exp x) - 1 / q) x := by
  have hq₀ : 0 < q := by linarith
  have hp : 0 < q - 1 + exp x := by linarith [exp_pos x]
  have h := ((((hasDerivAt_exp x).const_add (q - 1)).div_const q).log (by positivity)).sub
    ((hasDerivAt_id x).div_const q)
  have e : exp x / (q - 1 + exp x) - 1 / q = exp x / q / ((q - 1 + exp x) / q) - 1 / q := by
    field_simp
  rw [e]
  exact h

/-- The derivative in a form that shows its sign. -/
theorem colorLog_deriv_eq (hq : 1 ≤ q) (x : ℝ) :
    exp x / (q - 1 + exp x) - 1 / q = (q - 1) * (exp x - 1) / (q * (q - 1 + exp x)) := by
  have hq₀ : 0 < q := by linarith
  have hp : 0 < q - 1 + exp x := by linarith [exp_pos x]
  field_simp
  ring

theorem colorLog_deriv_neg_eq (hq : 1 ≤ q) (x : ℝ) :
    -(exp (-x) / (q - 1 + exp (-x)) - 1 / q) =
      (q - 1) * (exp x - 1) / (q * ((q - 1) * exp x + 1)) := by
  have hq₀ : 0 < q := by linarith
  have hx := exp_pos x
  have hp : 0 < q - 1 + (exp x)⁻¹ := by
    have := inv_pos.mpr hx
    linarith
  have hp' : 0 < (q - 1) * exp x + 1 := by nlinarith
  rw [exp_neg]
  have e : q - 1 + (exp x)⁻¹ = ((q - 1) * exp x + 1) / exp x := by
    field_simp
  rw [e]
  field_simp
  ring

/-- The lower bound for the derivative. -/
theorem le_colorLog_deriv (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    (q - 1) / q ^ 2 * (1 - exp (-x)) ≤ exp x / (q - 1 + exp x) - 1 / q := by
  have hq₀ : 0 < q := by linarith
  have h₁ := one_le_exp hx
  have hp : 0 < q - 1 + exp x := by linarith
  rw [colorLog_deriv_eq hq, exp_neg, ← sub_nonneg]
  have : (q - 1) * (exp x - 1) / (q * (q - 1 + exp x)) - (q - 1) / q ^ 2 * (1 - (exp x)⁻¹) =
      (q - 1) ^ 2 * (exp x - 1) ^ 2 / (q ^ 2 * (q - 1 + exp x) * exp x) := by
    have := (exp_pos x).ne'
    field_simp
    ring
  rw [this]
  positivity

/-- A function with nonnegative derivative on the half line is nonnegative if it is `0` at `0`. -/
theorem nonneg_of_hasDerivAt {F F' : ℝ → ℝ} (h₀ : F 0 = 0)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F' x) x) (hF' : ∀ x, 0 ≤ x → 0 ≤ F' x) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ F x := by
  have : MonotoneOn F (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hF z (interior_subset hz)).hasDerivWithinAt)
    fun z hz ↦ hF' z (interior_subset hz)
  exact h₀ ▸ this Set.self_mem_Ici hx hx

theorem colorLog_nonneg (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ colorLog q x := by
  refine nonneg_of_hasDerivAt (colorLog_zero hq) (fun x _ ↦ hasDerivAt_colorLog hq x)
    (fun x hx ↦ ?_) hx
  rw [colorLog_deriv_eq hq]
  have := one_le_exp hx
  have : 0 < q - 1 + exp x := by linarith
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem hasDerivAt_colorLog_neg (hq : 1 ≤ q) (x : ℝ) :
    HasDerivAt (fun x ↦ colorLog q (-x)) (-(exp (-x) / (q - 1 + exp (-x)) - 1 / q)) x := by
  have h := (hasDerivAt_colorLog hq (-x)).comp x (hasDerivAt_neg x)
  rw [mul_neg_one] at h
  exact h

theorem colorLog_le_neg (hq : 1 ≤ q) (hq₂ : q ≤ 2) {x : ℝ} (hx : 0 ≤ x) :
    colorLog q x ≤ colorLog q (-x) := by
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt (F := fun x ↦ colorLog q (-x) - colorLog q x) (by simp)
    (fun x _ ↦ (hasDerivAt_colorLog_neg hq x).sub (hasDerivAt_colorLog hq x)) (fun x hx ↦ ?_) hx
  rw [colorLog_deriv_neg_eq hq, colorLog_deriv_eq hq, sub_nonneg]
  have := one_le_exp hx
  have h₁ : 0 < (q - 1) * exp x + 1 := by nlinarith
  refine div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

/-- The active and the inactive color are compared, at the cost of a small multiple of `I` at a
larger field. -/
theorem colorLog_compare (hq : 1 ≤ q) {t h : ℝ} (ht : 0 < t) (ht₁ : 100 * t ≤ 1) (hh : 1 ≤ h)
    (hth : (1 - 5 * t) * (q - 1) + 10 * t * h = 1 + 5 * t) {x : ℝ} (hx : 0 ≤ x) :
    (1 + 5 * t) * colorLog q x ≤
      (1 - 5 * t) * colorLog q (-x) + 10 * t / h ^ 2 * colorLog q (h * x) := by
  have hq₀ : 0 < q := by linarith
  have hh₀ : 0 < h := by linarith
  rw [← sub_nonneg]
  refine nonneg_of_hasDerivAt (F := fun x ↦ (1 - 5 * t) * colorLog q (-x) +
    10 * t / h ^ 2 * colorLog q (h * x) - (1 + 5 * t) * colorLog q x) (by simp [hq])
    (fun x _ ↦ (((hasDerivAt_colorLog_neg hq x).const_mul _).add
      (((hasDerivAt_colorLog hq (h * x)).comp x
        ((hasDerivAt_id x).const_mul h)).const_mul _)).sub
      ((hasDerivAt_colorLog hq x).const_mul _)) (fun x hx ↦ ?_) hx
  rw [colorLog_deriv_neg_eq hq, colorLog_deriv_eq hq, colorLog_deriv_eq hq, mul_one]
  set u := exp x - 1 with hu
  have hu₀ : 0 ≤ u := by have := one_le_exp hx; linarith
  have hv : h * u ≤ exp (h * x) - 1 := by
    have h' := one_add_mul_self_le_rpow_one_add (s := u) (by linarith) hh
    have e : (1 + u) ^ h = exp (h * x) := by
      rw [hu, add_sub_cancel, ← exp_mul, mul_comm]
    rw [e] at h'
    linarith
  have hv₀ : 0 ≤ h * u := by positivity
  have hx' : exp x = 1 + u := by rw [hu]; ring
  have m : (q - 1) * (h * u) / (q * (q + h * u)) ≤
      (q - 1) * (exp (h * x) - 1) / (q * (q - 1 + exp (h * x))) := by
    rw [div_le_div_iff₀ (by positivity) (by
      have := exp_pos (h * x)
      have : 0 < q - 1 + exp (h * x) := by linarith
      positivity)]
    have : 0 ≤ (q - 1) * q * q * (exp (h * x) - 1 - h * u) :=
      mul_nonneg (by have : 0 ≤ q - 1 := by linarith
                     positivity) (by linarith)
    nlinarith
  have hc : 0 ≤ 10 * t / h ^ 2 * h := by positivity
  have key : 0 ≤ (1 - 5 * t) * ((q - 1) * u / (q * (q + (q - 1) * u))) +
      10 * t / h ^ 2 * ((q - 1) * (h * u) / (q * (q + h * u)) * h) -
      (1 + 5 * t) * ((q - 1) * u / (q * (q + u))) := by
    have inv_ge : ∀ z, 0 ≤ z → 1 / (q + u) - u * (z - 1) / (q + u) ^ 2 ≤ 1 / (q + z * u) := by
      intro z hz
      rw [← sub_nonneg]
      have : 1 / (q + z * u) - (1 / (q + u) - u * (z - 1) / (q + u) ^ 2) =
          (u * (z - 1)) ^ 2 / ((q + z * u) * (q + u) ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity
    have i₁ := mul_le_mul_of_nonneg_left (inv_ge (q - 1) (by linarith))
      (by linarith : 0 ≤ 1 - 5 * t)
    have i₂ := mul_le_mul_of_nonneg_left (inv_ge h hh₀.le) (by linarith : 0 ≤ 10 * t)
    have i : 0 ≤ (1 - 5 * t) * (1 / (q + (q - 1) * u)) + 10 * t * (1 / (q + h * u)) -
        (1 + 5 * t) * (1 / (q + u)) := by
      have e : (1 - 5 * t) * (1 / (q + u) - u * (q - 1 - 1) / (q + u) ^ 2) +
          10 * t * (1 / (q + u) - u * (h - 1) / (q + u) ^ 2) = (1 + 5 * t) * (1 / (q + u)) := by
        linear_combination (-(u / (q + u) ^ 2)) * hth
      linarith
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ q - 1) hu₀) i
    have e : (1 - 5 * t) * ((q - 1) * u / (q * (q + (q - 1) * u))) +
        10 * t / h ^ 2 * ((q - 1) * (h * u) / (q * (q + h * u)) * h) -
        (1 + 5 * t) * ((q - 1) * u / (q * (q + u))) =
        (q - 1) * u * ((1 - 5 * t) * (1 / (q + (q - 1) * u)) + 10 * t * (1 / (q + h * u)) -
          (1 + 5 * t) * (1 / (q + u))) / q := by
      have h₁ : 0 < q + (q - 1) * u := by nlinarith
      field_simp
    rw [e]
    positivity
  have e₁ : q * ((q - 1) * exp x + 1) = q * (q + (q - 1) * u) := by rw [hx']; ring
  have e₂ : q * (q - 1 + exp x) = q * (q + u) := by rw [hx']; ring
  rw [e₁, e₂]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m hh₀.le)
    (by positivity : 0 ≤ 10 * t / h ^ 2)
  linarith

/-- The tangent at zero lies above the power that appears in the estimate for one vertex. -/
theorem rpow_le_tangent (hq : 1 ≤ q) {a m : ℝ} (ha : 0 < a) (haq : q * a ≤ 2 - q) (hm : 0 ≤ m)
    (hm₁ : m ≤ 1) : ((1 - m) / (1 + (q - 1) * m)) ^ a ≤ 1 - q * a * m := by
  have hq₀ : 0 < q := by linarith
  have hqa : q * a ≤ 1 := by linarith
  rcases hm₁.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_div, zero_rpow ha.ne']
    linarith
  have d₁ : ∀ z, 0 ≤ z → z ≤ m → 0 < 1 - z := fun z _ hz ↦ by linarith
  have d₂ : ∀ z, 0 ≤ z → 0 < 1 + (q - 1) * z := fun z hz ↦ by
    have := mul_nonneg (by linarith : 0 ≤ q - 1) hz
    linarith
  have d₃ : ∀ z, 0 ≤ z → z ≤ m → 0 < 1 - q * a * z := fun z hz hzm ↦ by nlinarith [mul_pos hq₀ ha]
  let F : ℝ → ℝ := fun z ↦ log (1 - q * a * z) - a * log (1 - z) + a * log (1 + (q - 1) * z)
  have hF : ∀ z, 0 ≤ z → z ≤ m → HasDerivAt F
      (-(q * a) / (1 - q * a * z) - a * (-1 / (1 - z)) + a * ((q - 1) / (1 + (q - 1) * z)))
      z := by
    intro z hz hzm
    have e₁ : HasDerivAt (fun z ↦ 1 - q * a * z) (-(q * a)) z := by
      simpa using ((hasDerivAt_id z).const_mul (q * a)).const_sub 1
    have e₂ : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have e₃ : HasDerivAt (fun z ↦ 1 + (q - 1) * z) (q - 1) z := by
      simpa using ((hasDerivAt_id z).const_mul (q - 1)).const_add 1
    exact ((e₁.log (d₃ z hz hzm).ne').sub ((e₂.log (d₁ z hz hzm).ne').const_mul a)).add
      ((e₃.log (d₂ z hz).ne').const_mul a)
  have hmono : MonotoneOn F (Set.Icc 0 m) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 m)
      (fun z hz ↦ (hF z hz.1 hz.2).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hF z (interior_subset hz).1 (interior_subset hz).2).hasDerivWithinAt)
      fun z hz ↦ ?_
    obtain ⟨hz₀, hzm⟩ := interior_subset hz
    have h₁ := d₁ z hz₀ hzm
    have h₂ := d₂ z hz₀
    have h₃ := d₃ z hz₀ hzm
    have e : -(q * a) / (1 - q * a * z) - a * (-1 / (1 - z)) +
        a * ((q - 1) / (1 + (q - 1) * z)) =
        q * a * z * (2 - q - q * a + (q - 1) * z) /
          ((1 - q * a * z) * (1 - z) * (1 + (q - 1) * z)) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ 2 - q - q * a + (q - 1) * z :=
      add_nonneg (by linarith) (mul_nonneg (by linarith) hz₀)
    positivity
  have h₀ : F 0 ≤ F m := hmono ⟨le_rfl, hm⟩ ⟨hm, le_rfl⟩ hm
  have hF₀ : F 0 = 0 := by simp [F]
  have h₁ := d₁ m hm le_rfl
  have h₂ := d₂ m hm
  have h₃ := d₃ m hm le_rfl
  rw [← log_le_log_iff (by positivity) h₃, log_rpow (by positivity), log_div h₁.ne' h₂.ne']
  simp only [hF₀, F] at h₀
  linarith

end StatMech.Separation
