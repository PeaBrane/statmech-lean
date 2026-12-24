module

public import StatMech.FK.Tiles.Inputs
public import StatMech.FK.Tiles.Leaf
import Mathlib.Analysis.MeanInequalities

/-!
# The value of one leaf, from the means of its local factors

* `Diagram.norm_value_empty_pos`: the partition function of the empty torus is positive.
* `Diagram.LeafInputs.norm_value_le`: the value of a leaf is at most the exponential of its baseline
  and of the costs of its marks and distant points, up to a small power of the mesh. This is Steps 4
  and 5 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {D : Diagram M}

/-! ### The empty torus -/

theorem switchWeight_pos (h₀ : 0 < lam) (h₁ : lam < π) : 0 < switchWeight lam :=
  div_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (sin_pos_of_pos_of_lt_pi h₀ h₁)

/-- The partition function of the empty torus is positive. -/
theorem norm_value_empty_pos (h₀ : 0 < lam) (h₁ : lam < π) : 0 < ‖(empty M).value lam‖ := by
  have hs := switchWeight_pos h₀ h₁
  have hc : 0 < cos (lam / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp : ∀ x : Fin 4 → Bool, 0 ≤ pairings lam (x 0) (x 1) (x 2) (x 3) := fun x ↦ by
    unfold pairings; split_ifs <;> positivity
  set u : (Flag M → Bool) → ℝ := fun c ↦ if (empty M).Fits c then
    ∏ t : Tile M, (switchWeight lam * pairings lam (c (t, 0)) (c (t, 1)) (c (t, 2)) (c (t, 3)))
    else 0 with hu
  have e : (empty M).value lam = ((∑ c, u c : ℝ) : ℂ) := by
    rw [value, Complex.ofReal_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hu]
    simp only
    split_ifs
    · rw [prod_eq_one (s := univ) (f := fun f ↦ (empty M).sideWeight lam f (c f)) fun f _ ↦ by
        simp [sideWeight, empty], mul_one, Complex.ofReal_prod]
      exact prod_congr rfl fun t _ ↦ tileWeight_eq (.inl rfl) lam _
    · simp
  have hu₀ : ∀ c, 0 ≤ u c := fun c ↦ by
    rw [hu]; simp only; split_ifs
    · exact prod_nonneg fun t _ ↦ mul_nonneg hs.le (hp fun d ↦ c (t, d))
    · exact le_rfl
  have hpos : 0 < ∑ c, u c := by
    refine sum_pos' (fun c _ ↦ hu₀ c) ⟨fun f ↦ decide (f.2.val < 2), mem_univ _, ?_⟩
    have hf : (empty M).Fits fun f ↦ decide (f.2.val < 2) := by
      rintro ⟨t, d⟩ -
      change decide ((d + 2).val < 2) = !decide (d.val < 2)
      revert d; decide
    rw [hu]
    simp only [ite_eq_left hf]
    refine prod_pos fun t _ ↦ mul_pos hs ?_
    simp [pairings]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact hpos

/-! ### Capped means -/

theorem capWeight_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) : 0 ≤ D.capWeight lam cap σ := by
  have := switchWeight_pos h₀ (by linarith [pi_pos])
  have : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  unfold capWeight
  positivity

theorem sum_capWeight_mul (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (cap : Flag M → Flag M)
    (g : (Tile M → Bool) → ℝ) : ∑ σ, D.capWeight lam cap σ * g σ =
      (∑ σ, D.capWeight lam cap σ) * D.capMean lam cap g := by
  obtain h | h := (sum_nonneg fun σ (_ : σ ∈ univ) ↦
    capWeight_nonneg (D := D) h₀ h₁ cap σ).eq_or_lt
  · rw [← h, zero_mul]
    have := (sum_eq_zero_iff_of_nonneg fun σ _ ↦ capWeight_nonneg h₀ h₁ cap σ).1 h.symm
    exact sum_eq_zero fun σ hσ ↦ by rw [this σ hσ, zero_mul]
  · rw [capMean, mul_div_cancel₀ _ h.ne']

theorem capMean_mono (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (cap : Flag M → Flag M)
    {g g' : (Tile M → Bool) → ℝ} (h : ∀ σ, g σ ≤ g' σ) :
    D.capMean lam cap g ≤ D.capMean lam cap g' :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h σ) (capWeight_nonneg h₀ h₁ cap σ))
    (sum_nonneg fun σ _ ↦ capWeight_nonneg h₀ h₁ cap σ)

theorem capMean_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (cap : Flag M → Flag M)
    {g : (Tile M → Bool) → ℝ} (h : ∀ σ, 0 ≤ g σ) : 0 ≤ D.capMean lam cap g :=
  div_nonneg (sum_nonneg fun σ _ ↦ mul_nonneg (capWeight_nonneg h₀ h₁ cap σ) (h σ))
    (sum_nonneg fun σ _ ↦ capWeight_nonneg h₀ h₁ cap σ)

/-- Hölder's inequality for three functions, with upper bounds for the means. -/
theorem capMean_mul_le (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (cap : Flag M → Flag M) {θ a b c : ℝ}
    (hθ : 0 < θ) (hθ' : 2 * θ ≤ 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {X F : (Tile M → Bool) → ℝ} (hX : ∀ σ, 0 < X σ) (hF : ∀ σ, 0 ≤ F σ)
    (h₂ : D.capMean lam cap (fun σ ↦ X σ ^ θ⁻¹) ≤ a) (h₃ : D.capMean lam cap F ≤ b)
    (h₄ : D.capMean lam cap (fun σ ↦ F σ ^ 2) ≤ c) :
    D.capMean lam cap (fun σ ↦ X σ * F σ) ≤ a ^ θ * b ^ (1 - 2 * θ) * c ^ θ := by
  set E := a ^ θ * b ^ (1 - 2 * θ) * c ^ θ with hE
  have hE₀ : 0 < E := by positivity
  have key : ∀ σ, X σ * F σ ≤
      E * (θ / a * X σ ^ θ⁻¹ + (1 - 2 * θ) / b * F σ + θ / c * F σ ^ 2) := by
    intro σ
    obtain h | h := (hF σ).eq_or_lt
    · rw [← h, mul_zero]
      have := rpow_nonneg (hX σ).le θ⁻¹
      positivity
    have hx := hX σ
    have := Real.geom_mean_le_arith_mean3_weighted (w₁ := θ) (w₂ := 1 - 2 * θ) (w₃ := θ)
      (p₁ := X σ ^ θ⁻¹ / a) (p₂ := F σ / b) (p₃ := F σ ^ 2 / c) hθ.le (by linarith) hθ.le
      (by positivity) (by positivity) (by positivity) (by ring)
    have e : (X σ ^ θ⁻¹ / a) ^ θ * (F σ / b) ^ (1 - 2 * θ) * (F σ ^ 2 / c) ^ θ =
        X σ * F σ / E := by
      rw [div_rpow (by positivity) ha.le, div_rpow h.le hb.le, div_rpow (by positivity) hc.le,
        ← rpow_mul hx.le, inv_mul_cancel₀ hθ.ne', rpow_one, ← rpow_natCast, ← rpow_mul h.le, hE]
      have : F σ ^ (1 - 2 * θ) * F σ ^ (((2 : ℕ) : ℝ) * θ) = F σ := by
        rw [← rpow_add h]; push_cast; rw [sub_add_cancel, rpow_one]
      rw [div_mul_div_comm, div_mul_div_comm, mul_assoc (X σ), this]
    rw [e, div_le_iff₀ hE₀] at this
    refine this.trans (le_of_eq ?_)
    ring
  refine (capMean_mono h₀ h₁ cap key).trans ?_
  have e : D.capMean lam cap (fun σ ↦ E * (θ / a * X σ ^ θ⁻¹ + (1 - 2 * θ) / b * F σ +
      θ / c * F σ ^ 2)) = E * (θ / a * D.capMean lam cap (fun σ ↦ X σ ^ θ⁻¹) +
        (1 - 2 * θ) / b * D.capMean lam cap F + θ / c * D.capMean lam cap (fun σ ↦ F σ ^ 2)) := by
    simp only [capMean, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun σ _ ↦ by ring
  rw [e]
  refine mul_le_of_le_one_right hE₀.le ?_
  have e₁ : θ / a * D.capMean lam cap (fun σ ↦ X σ ^ θ⁻¹) ≤ θ / a * a :=
    mul_le_mul_of_nonneg_left h₂ (by positivity)
  have e₂ : (1 - 2 * θ) / b * D.capMean lam cap F ≤ (1 - 2 * θ) / b * b :=
    mul_le_mul_of_nonneg_left h₃ (div_nonneg (by linarith) hb.le)
  have e₃ : θ / c * D.capMean lam cap (fun σ ↦ F σ ^ 2) ≤ θ / c * c :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [div_mul_cancel₀ _ ha.ne'] at e₁
  rw [div_mul_cancel₀ _ hb.ne'] at e₂
  rw [div_mul_cancel₀ _ hc.ne'] at e₃
  linarith

/-! ### One leaf -/

/-- **The value of one leaf.** The marks and the distant points have their costs, up to a small
power of the mesh, which is `exp Λ` to the power `δ`. -/
theorem LeafInputs.norm_value_le {A δ K : ℝ} {n : ℕ} {cap : Flag M → Flag M} {P Q : ℝ} {G : ℝ → ℝ}
    {β : Diagram M → ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hD : D.Regular r) (hcap : D.Caps cap)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h : D.LeafInputs lam r A δ K n cap P Q G β) :
    ‖D.value lam‖ ≤ ‖(empty M).value lam‖ * exp (β D +
      (∑ f with D.Mark f, (D.markCost lam P Q f + (K + δ / 2 * (A * log n + K))) +
        ∑ v with D.Point v, (G (D.charge v) - G |D.charge v| + (K + δ / 2 * (A * log n + K)))) +
      (3 * K + δ * (A * log n + K))) := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hZ := norm_value_empty_pos (M := M) h₀ (by linarith [pi_pos])
  set Z := ‖(empty M).value lam‖ with hZ'
  set Λ := A * log n + K with hΛ
  have hΛ₀ : 0 ≤ Λ := add_nonneg (mul_nonneg hA (log_natCast_nonneg n)) hK
  set X : (Tile M → Bool) → ℝ := fun σ ↦ (2 / sin lam) ^ D.passages r σ with hX
  set F : (Tile M → Bool) → ℝ := fun σ ↦ D.localFactor lam r σ with hF
  have hX₀ : ∀ σ, 0 < X σ := fun σ ↦ by simp only [hX]; positivity
  have hF₀ : ∀ σ, 0 ≤ F σ := fun σ ↦ by
    simp only [hF]
    rw [localFactor_eq]
    exact prod_nonneg fun S _ ↦ strandFactor_nonneg hsin hcos S
  set T := D.capMean lam cap fun σ ↦ (cos lam / sin lam) ^ D.arcsAtTips r σ with hT
  have hT₀ : 0 < T := (exp_pos _).trans_le h.tips_ge
  set E := K + (∑ f with D.Mark f, (D.markCost lam P Q f + K) +
    ∑ v with D.Point v, (G (D.charge v) + K)) with hE
  set N : ℝ := #{f | D.Mark f} + #{v | D.Point v} with hN
  -- The mean of the local factors, from above.
  have hb : D.capMean lam cap F ≤ T * exp E := by
    refine h.indep.trans ?_
    rw [hE, exp_add, exp_add, exp_sum, exp_sum]
    have p₁ : ∏ f with D.Mark f, D.capMean lam cap
        (fun σ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r σ f) ≤
        ∏ f with D.Mark f, exp (D.markCost lam P Q f + K) :=
      prod_le_prod₀ (fun f _ ↦ capMean_nonneg h₀ h₁ cap fun σ ↦ by
        unfold arcWeight; positivity) fun f hf ↦ h.mark f (mem_filter.1 hf).2
    have p₂ : ∏ v with D.Point v, D.capMean lam cap
        (fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v) ≤
        ∏ v with D.Point v, exp (G (D.charge v) + K) :=
      prod_le_prod₀ (fun v _ ↦ capMean_nonneg h₀ h₁ cap fun σ ↦ by positivity)
        fun v hv ↦ h.point v (mem_filter.1 hv).2
    have q₁ : 0 ≤ ∏ v with D.Point v, D.capMean lam cap
        (fun σ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r σ v) :=
      prod_nonneg fun v _ ↦ capMean_nonneg h₀ h₁ cap fun σ ↦ by positivity
    calc _ ≤ exp K * (∏ f with D.Mark f, exp (D.markCost lam P Q f + K)) * T *
          ∏ v with D.Point v, exp (G (D.charge v) + K) := by gcongr
      _ = _ := by ring
  -- The bound is not small.
  have hE₁ : -(Λ * (1 + N)) ≤ log (T * exp E) := by
    rw [log_mul hT₀.ne' (exp_pos _).ne', log_exp]
    have t₁ : -Λ ≤ log T := (le_log_iff_exp_le hT₀).2 h.tips_ge
    have t₂ : ∑ f with D.Mark f, -Λ ≤ ∑ f with D.Mark f, (D.markCost lam P Q f + K) :=
      sum_le_sum fun f hf ↦ by linarith [h.mark_ge f (mem_filter.1 hf).2]
    have t₃ : ∑ v with D.Point v, -Λ ≤ ∑ v with D.Point v, (G (D.charge v) + K) :=
      sum_le_sum fun v hv ↦ by linarith [h.point_ge v (mem_filter.1 hv).2]
    rw [sum_const, nsmul_eq_mul] at t₂ t₃
    rw [hE, hN]
    linarith
  clear_value E N
  have hol := capMean_mul_le (D := D) h₀ h₁ cap (θ := δ / 4) (a := exp K) (b := T * exp E)
    (c := exp Λ) (by linarith) (by linarith) (exp_pos _) (by positivity) (exp_pos _) hX₀ hF₀ (by
      refine le_trans (le_of_eq (congrArg _ (funext fun σ ↦ ?_))) h.large
      simp only [hX]
      rw [← rpow_natCast, ← rpow_mul (by positivity), inv_div]
      congr 1; ring) hb h.square
  have hol' : D.capMean lam cap (fun σ ↦ X σ * F σ) ≤
      T * exp (E + K + δ / 2 * Λ * N + δ * Λ) := by
    refine hol.trans ?_
    have hTE : 0 < T * exp E := by positivity
    rw [rpow_sub hTE, rpow_one, ← exp_mul, ← exp_mul]
    have : ((T * exp E) ^ (2 * (δ / 4)))⁻¹ ≤ exp (δ / 2 * (Λ * (1 + N))) := by
      rw [rpow_def_of_pos hTE, ← exp_neg]
      refine exp_le_exp.2 ?_
      nlinarith
    have k₁ : K * (δ / 4) ≤ K := by nlinarith
    calc exp (K * (δ / 4)) * (T * exp E / (T * exp E) ^ (2 * (δ / 4))) * exp (Λ * (δ / 4))
        = T * exp E * exp (K * (δ / 4)) * exp (Λ * (δ / 4)) *
          ((T * exp E) ^ (2 * (δ / 4)))⁻¹ := by ring
      _ ≤ T * exp E * exp K * exp (Λ * (δ / 4)) * exp (δ / 2 * (Λ * (1 + N))) := by gcongr
      _ = T * exp (E + K + (Λ * (δ / 4)) + δ / 2 * (Λ * (1 + N))) := by
        rw [exp_add, exp_add, exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hT₀.le
        nlinarith [mul_nonneg hδ.le hΛ₀]
  have hw : ∀ σ, 0 ≤ D.capWeight lam cap σ := capWeight_nonneg h₀ h₁ cap
  -- The switches.
  have val : ‖D.value lam‖ ≤ Z * ((∑ σ, D.capWeight lam cap σ) *
      D.capMean lam cap (fun σ ↦ X σ * F σ)) := by
    refine (norm_value_le_passages h₀ h₁ hD hcap).trans (le_of_eq ?_)
    rw [← sum_capWeight_mul h₀ h₁, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [capWeight, hX, hF, ← hZ']
    field_simp
  refine val.trans (mul_le_mul_of_nonneg_left ?_ hZ.le)
  have hS : 0 ≤ ∑ σ, D.capWeight lam cap σ := sum_nonneg fun σ _ ↦ hw σ
  set S := ∑ σ, D.capWeight lam cap σ with hS'
  have base : S * T ≤ exp (β D + K - ∑ v with D.Point v, G |D.charge v|) := by
    rw [exp_sub, le_div_iff₀ (exp_pos _)]
    exact h.baseline
  calc S * D.capMean lam cap (fun σ ↦ X σ * F σ)
      ≤ S * (T * exp (E + K + δ / 2 * Λ * N + δ * Λ)) := mul_le_mul_of_nonneg_left hol' hS
    _ = S * T * exp (E + K + δ / 2 * Λ * N + δ * Λ) := by ring
    _ ≤ exp (β D + K - ∑ v with D.Point v, G |D.charge v|) *
        exp (E + K + δ / 2 * Λ * N + δ * Λ) := by gcongr
    _ = _ := by
      rw [← exp_add]
      congr 1
      simp only [hE, hN, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring

end Diagram
end StatMech.Tiles
