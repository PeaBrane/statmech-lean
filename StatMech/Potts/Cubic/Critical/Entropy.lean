module

public import StatMech.Potts.Cubic.Critical.Colors

/-!
# Entropy comparison with product laws

The logarithm of the partition sum is at least the free energy of every product law, and at most
the free energy of the infinite temperature law plus the coupling times the mean energy.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Critical

section Jensen
variable {Ω : Type*} [Fintype Ω] (μ : Weight Ω)

theorem expect_mul (a : ℝ) (f : Ω → ℝ) : μ.expect (fun x ↦ a * f x) = a * μ.expect f :=
  μ.expect_smul a f

theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [Weight.expect_prob, mul_sum]
  exact sum_comm

theorem exp_expect_le (f : Ω → ℝ) :
    Real.exp (μ.expect f) ≤ μ.expect (fun x ↦ Real.exp (f x)) := by
  have h := μ.expect_mono (f := fun x ↦ Real.exp (μ.expect f) * (1 - μ.expect f) +
    Real.exp (μ.expect f) * f x) (g := fun x ↦ Real.exp (f x)) fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x - μ.expect f))
        (Real.exp_pos (μ.expect f)).le
      rw [← Real.exp_add, add_sub_cancel] at h1
      linarith
  rw [Weight.expect_add, Weight.expect_const, expect_mul] at h
  linarith

end Jensen

variable {d N q : ℕ} [NeZero N] [NeZero q] {β : ℝ}

theorem log_total_le (hβ : 0 ≤ β) :
    Real.log (torusSpin d N q β).total ≤
      Fintype.card (Torus d N) * Real.log q + β * (torusSpin d N q β).expect agree := by
  set μ := torusSpin d N q β with hμ
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h := exp_expect_le μ (fun σ ↦ (-β) * agree σ)
  rw [expect_mul] at h
  have h1 : μ.expect (fun σ ↦ Real.exp (-β * agree σ)) =
      μ.total⁻¹ * (q : ℝ) ^ Fintype.card (Torus d N) := by
    unfold Weight.expect
    rw [smul_eq_mul]
    congr 1
    calc ∑ σ, μ.mass σ • Real.exp (-β * agree σ) = ∑ _σ : Torus d N → Fin q, (1 : ℝ) := by
          refine sum_congr rfl fun σ _ ↦ ?_
          rw [hμ, mass_eq hβ, smul_eq_mul, ← Real.exp_add]
          simp
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_pow]
  rw [h1] at h
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul (inv_ne_zero μ.total_pos.ne') (by positivity), Real.log_inv,
    Real.log_pow] at h2
  linarith

theorem point_le_log_total (hβ : 0 ≤ β) :
    Fintype.card (Torus d N) * (d * β) ≤ Real.log (torusSpin d N q β).total := by
  rw [Real.le_log_iff_exp_le (Weight.total_pos _)]
  have h := single_le_sum (f := (torusSpin d N q β).mass) (fun σ _ ↦ Weight.nonneg _ σ)
    (mem_univ (fun _ : Torus d N ↦ (0 : Fin q)))
  refine le_trans (le_of_eq ?_) h
  rw [mass_eq hβ]
  congr 1
  simp only [agree, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

variable (w : Weight (Fin q))

omit [NeZero q] in
theorem product_expect_one (x : Torus d N) (g : Fin q → ℝ) :
    (Weight.product fun _ : Torus d N ↦ w).expect (fun σ ↦ g (σ x)) = w.expect g := by
  rw [← Weight.resample (fun _ ↦ w) (fun _ ↦ w) x fun _ _ ↦ rfl]
  simp only [Function.update_self, Weight.expect_const]

omit [NeZero q] in
theorem product_expect_pair {x y : Torus d N} (h : x ≠ y) :
    (Weight.product fun _ : Torus d N ↦ w).expect (fun σ ↦ if σ x = σ y then (1 : ℝ) else 0) =
      ∑ c, w.prob c ^ 2 := by
  rw [← Weight.resample (fun _ ↦ w) (fun _ ↦ w) y fun _ _ ↦ rfl]
  simp only [Function.update_self, Function.update_of_ne h]
  have h1 (b : Fin q) : w.expect (fun c ↦ if b = c then (1 : ℝ) else 0) = w.prob b := by
    simp [Weight.expect_prob]
  simp only [h1]
  rw [product_expect_one w x w.prob, Weight.expect_prob]
  exact sum_congr rfl fun c _ ↦ by ring

theorem product_le_log_total (hN : 1 < N) (hβ : 0 ≤ β) (hw : ∀ c, 0 < w.prob c) :
    Fintype.card (Torus d N) *
        (d * β * ∑ c, w.prob c ^ 2 - ∑ c, w.prob c * Real.log (w.prob c)) ≤
      Real.log (torusSpin d N q β).total := by
  rw [Real.le_log_iff_exp_le (Weight.total_pos _)]
  set P := Weight.product fun _ : Torus d N ↦ w with hP
  have h := exp_expect_le P
    (fun σ ↦ β * agree σ + -1 * ∑ x, Real.log (w.prob (σ x)))
  have h1 : P.expect (fun σ ↦ β * agree σ + -1 * ∑ x, Real.log (w.prob (σ x))) =
      Fintype.card (Torus d N) *
        (d * β * ∑ c, w.prob c ^ 2 - ∑ c, w.prob c * Real.log (w.prob c)) := by
    rw [Weight.expect_add, expect_mul, expect_mul, expect_sum]
    simp only [product_expect_one w _ (fun c ↦ Real.log (w.prob c)), Weight.expect_prob w, hP]
    have h2 : P.expect agree = d * Fintype.card (Torus d N) * ∑ c, w.prob c ^ 2 := by
      unfold agree
      rw [expect_sum]
      simp only [expect_sum]
      have h3 (i : Fin d) (x : Torus d N) : x ≠ x + shift N i := by
        simpa using (shift_ne_zero hN i)
      simp only [hP, product_expect_pair w (h3 _ _), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [← hP, h2]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [← h1]
  refine h.trans (le_of_eq ?_)
  rw [Weight.expect_prob, Weight.total]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [mass_eq hβ, hP, Weight.product_prob, Real.exp_add, neg_one_mul, Real.exp_neg, Real.exp_sum]
  simp only [Real.exp_log (hw _)]
  have h4 : ∏ x, w.prob (σ x) ≠ 0 := (prod_pos fun x _ ↦ hw _).ne'
  field_simp

section Combine
variable {U : ℝ} (hU : ∀ x, (torusSpin d N q β).expect (fun σ ↦ near (σ x) σ x) ≤ U)
include hU

theorem expect_agree_le (hd : 0 < d) :
    (torusSpin d N q β).expect agree ≤ Fintype.card (Torus d N) * (d * U) := by
  have h : (torusSpin d N q β).expect agree =
      d * ∑ x, (torusSpin d N q β).expect (fun σ ↦ near (σ x) σ x) := by
    rw [← expect_sum, ← expect_mul]
    congr 1
    funext σ
    linarith [two_agree hd σ]
  rw [h]
  calc _ ≤ (d : ℝ) * ∑ _x : Torus d N, U :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hU x) (Nat.cast_nonneg d)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Every positive trial law bounds the coupling in terms of the mean local match. -/
theorem entropy_step (hd : 0 < d) (hN : 1 < N) (hβ : 0 ≤ β) (hw : ∀ c, 0 < w.prob c) :
    d * β * (∑ c, w.prob c ^ 2 - U) ≤ Real.log q + ∑ c, w.prob c * Real.log (w.prob c) := by
  have hc : (0 : ℝ) < Fintype.card (Torus d N) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := product_le_log_total (d := d) (N := N) w hN hβ hw
  have h2 := log_total_le (d := d) (N := N) (q := q) hβ
  have h3 := mul_le_mul_of_nonneg_left (expect_agree_le hU hd) hβ
  refine le_of_mul_le_mul_left ?_ hc
  linarith

/-- The constant configuration bounds the coupling in terms of the mean local match. -/
theorem entropy_step_point (hd : 0 < d) (hβ : 0 ≤ β) : d * β * (1 - U) ≤ Real.log q := by
  have hc : (0 : ℝ) < Fintype.card (Torus d N) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := point_le_log_total (d := d) (N := N) (q := q) hβ
  have h2 := log_total_le (d := d) (N := N) (q := q) hβ
  have h3 := mul_le_mul_of_nonneg_left (expect_agree_le hU hd) hβ
  refine le_of_mul_le_mul_left ?_ hc
  linarith

end Combine
end StatMech.Cubic.Critical
