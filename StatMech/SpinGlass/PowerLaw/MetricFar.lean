module

public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# Separated children at one split

The far-pair estimate in the proof of Theorem 1 of Pei, *Power-law spin-glass order on
positive-density sets without moment assumptions*. The child scale comes from §8.3 of
*Low-temperature order in one-dimensional spin glasses with power-law interactions*
(QRS revision `df3c65a`).
-/

@[expose] public section
noncomputable section
open Real
namespace StatMech.SpinGlass.PowerLaw.Metric

private theorem far_replacement {m h L x r u : ℝ} (hh₀ : 0 ≤ h)
    (hm : m ≤ L * exp x) (hh : h ≤ L * exp x) (hu : 1 ≤ u) (hr : x + x + r ≤ -u) :
    m * h * exp r ≤ L * L * (√u)⁻¹ := by
  calc
    _ ≤ (L * exp x) * (L * exp x) * exp r :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm hh hh₀ (hh₀.trans hh)) (exp_pos r).le
    _ = L * L * exp (x + x + r) := by rw [exp_add, exp_add]; ring
    _ ≤ L * L * exp (-u) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr) (mul_self_nonneg L)
    _ ≤ L * L * (√u)⁻¹ := by
      rw [exp_neg]
      apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg L)
      apply inv_anti₀ (sqrt_pos.mpr (zero_lt_one.trans_le hu))
      exact (sqrt_le_self_iff.mpr (.inr hu)).trans (by linarith only [add_one_le_exp u])

variable {g : ℝ}

/-- At sufficiently large splitting scales the sum of the four errors in
`Estimates.crossing` is uniformly bounded by a constant times the inverse square root
of the logarithmic scale. -/
theorem far_scale (hg : 1/2 < g) (hg' : g < 1) (b L : ℝ) (hL : 0 < L) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ t y m h : ℝ, T ≤ t → 0 ≤ y → y < 2*g*t/3 →
      exp (child g y t - slack g*t/2) ≤ m → exp (child g y t - slack g*t/2) ≤ h →
      m ≤ L * exp (child g y t) → h ≤ L * exp (child g y t) →
      let z := b + y - g*t + (log m + log h)/2
      1 ≤ z ∧ (√z)⁻¹ + (√m)⁻¹ + (√h)⁻¹ + m*h*exp (3*y - 3*g*(1-slack g)*t)
        ≤ D * (√t)⁻¹ := by
  let c := slack g / 4
  have hs : 0 < slack g := by unfold slack; linarith
  have hc : 0 < c := by unfold c; positivity
  refine ⟨max 1 ((1 + |b|) / c), (3 + L * L) * (√c)⁻¹, le_max_left .., by positivity, ?_⟩
  intro t y m h ht _ hy hm hh hm' hh'
  obtain ⟨ht₁, hb⟩ := max_le_iff.mp ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hct : 1 + |b| ≤ c * t := (div_le_iff₀' hc).mp hb
  have hct₁ : 1 ≤ c * t := by linarith only [hct, abs_nonneg b]
  have hm₀ := (exp_pos _).trans_le hm
  have hh₀ := (exp_pos _).trans_le hh
  have hz : c * t ≤ b + y - g*t + (log m + log h)/2 := by
    have hlog := add_le_add ((le_log_iff_exp_le hm₀).mpr hm) ((le_log_iff_exp_le hh₀).mpr hh)
    unfold child at hlog
    unfold c at hct ⊢
    linarith only [hlog, hct, neg_le_abs b]
  have hpop : c * t ≤ exp (child g y t - slack g*t/2) := by
    have hg₀ : 0 < g := by linarith
    refine le_trans ?_ (add_one_le_exp _)
    unfold c child
    linarith only [hy, mul_pos hs ht₀, mul_pos hg₀ ht₀]
  have hcoeff : 2 * (g + slack g) + 2*g/3 - 3*g*(1 - slack g) ≤ -c := by
    have hslack : 6 * slack g ≤ g / 3 := by unfold slack; linarith
    unfold c
    linarith only [hslack, hs, mul_le_of_le_one_left hs.le hg'.le]
  have hrep := far_replacement hh₀.le hm' hh' hct₁
    (r := 3*y - 3*g*(1-slack g)*t) (by
      unfold child
      linarith only [hy, mul_le_mul_of_nonneg_right hcoeff ht₀.le])
  have hroot {a : ℝ} (ha : c * t ≤ a) : (√a)⁻¹ ≤ (√(c * t))⁻¹ :=
    inv_anti₀ (by positivity) (sqrt_le_sqrt ha)
  refine ⟨hct₁.trans hz, ?_⟩
  have hsum := add_le_add (add_le_add (hroot hz) (hroot (hpop.trans hm))) (hroot (hpop.trans hh))
  refine (add_le_add hsum hrep).trans_eq ?_
  rw [sqrt_mul hc.le, mul_inv_rev]
  ring

end StatMech.SpinGlass.PowerLaw.Metric
