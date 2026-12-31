module

public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# Summing the losses along the metric scales

The finite descent in the proof of Theorem 1 of Pei, *Power-law spin-glass order
on positive-density sets without moment assumptions*. We measure the remaining
loss by a potential, so the bound is uniform in the number of splits.
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.SpinGlass.PowerLaw.Metric

private theorem rate_contract {r t x : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (hx : 0 < x)
    (h : x ≤ r * t) : rate t ≤ √(√r) * rate x := by
  have hs := sqrt_le_sqrt (sqrt_le_sqrt h)
  rw [sqrt_mul hr, sqrt_mul (sqrt_nonneg r)] at hs
  unfold rate
  rw [le_mul_inv_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  exact hs

variable {g K : ℝ}

/-- A terminal estimate and a loss of `K * rate t` per split give a uniform root estimate.
Here `n` is the logarithm of the root population. -/
theorem descent (hg : 1/2 < g) (hg' : g < 1) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (y n q : ℝ) (F : ℝ → ℝ → Prop), 1 ≤ y → 0 ≤ n → 0 ≤ q →
      (∀ t, 0 ≤ t → t ≤ n → (y/6 ≤ t ∨ t = n) → 2*g*t/3 ≤ y →
        F t (K * (rate y + q))) →
      (∀ t, 0 ≤ t → t ≤ n → y < 2*g*t/3 → ∀ z, F (child g y t) z →
        F t (z + K * rate t)) →
      (∀ t v w, F t v → v ≤ w → F t w) →
      F n (A * (rate y + q)) := by
  let r := g + slack g
  have hδ : 0 ≤ slack g := by unfold slack; linarith
  have hr : 0 ≤ r := by unfold r; linarith
  have hr' : r < 1 := by unfold r slack; linarith
  let c := √(√r)
  have hc : c < 1 := by
    simpa [c] using sqrt_lt_sqrt (sqrt_nonneg r) (sqrt_lt_sqrt hr hr')
  let B := K / (1 - c)
  have hB : 0 < B := div_pos hK (sub_pos.mpr hc)
  have hcost : B * (1 - c) = K := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
  refine ⟨K + B, add_pos hK hB, ?_⟩
  intro y n q F hy hn hq hstop hsplit hmono
  have hy' : 0 < y := by linarith
  -- Capping the subtracted term leaves room for a terminal root even when n < y/6.
  let D (t : ℝ) := min (rate y) (c * rate t)
  let S := (K + B) * (rate y + q)
  have descend : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ n → (y/6 ≤ t ∨ t = n) → t < m →
      F t (S - B * D t) := by
    intro m
    induction m with
    | zero =>
      intro t ht _ _ hm
      rw [Nat.cast_zero] at hm
      exact (not_lt.mpr ht hm).elim
    | succ m ih =>
      intro t ht htn hadm hm
      rcases le_or_gt (2*g*t/3) y with h | h
      · apply hmono _ _ _ (hstop t ht htn hadm h)
        have hD : D t ≤ rate y + q := (min_le_left _ _).trans (le_add_of_nonneg_right hq)
        unfold S
        linarith only [mul_le_mul_of_nonneg_left hD hB.le]
      have hyt : y ≤ t := by linarith only [h, ht, mul_le_mul_of_nonneg_right hg'.le ht]
      have hyx : y/6 ≤ child g y t := by
        unfold child
        linarith only [h, hy, mul_nonneg hδ ht]
      have hx : 0 < child g y t := (div_pos hy' (by norm_num)).trans_le hyx
      have hxt : child g y t ≤ t - 1 := by
        change r * t - y ≤ t - 1
        linarith only [hy, mul_le_mul_of_nonneg_right hr'.le ht]
      have hxn : child g y t ≤ n := by linarith only [hxt, htn]
      have hxm : child g y t < m := by
        rw [Nat.cast_succ] at hm
        linarith only [hxt, hm]
      apply hmono _ _ _ (hsplit t ht htn h _ (ih _ hx.le hxn (.inl hyx) hxm))
      have hnext : rate t ≤ D (child g y t) := by
        refine le_min (inv_anti₀ (by positivity) (sqrt_le_sqrt (sqrt_le_sqrt hyt))) ?_
        exact rate_contract hr (hy'.trans_le hyt) hx (sub_le_self _ hy'.le)
      have hD : D t ≤ c * rate t := min_le_right _ _
      linarith only [mul_le_mul_of_nonneg_left hnext hB.le,
        mul_le_mul_of_nonneg_left hD hB.le, congrArg (· * rate t) hcost]
  obtain ⟨m, hm⟩ := exists_nat_gt n
  apply hmono _ _ _ (descend m n hn le_rfl (.inr rfl) hm)
  have hD : 0 ≤ D n := by unfold D c rate; positivity
  exact sub_le_self _ (mul_nonneg hB.le hD)

end StatMech.SpinGlass.PowerLaw.Metric
