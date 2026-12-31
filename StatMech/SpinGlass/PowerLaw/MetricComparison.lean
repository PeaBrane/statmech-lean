module

public import StatMech.SpinGlass.PowerLaw.MetricOrder
public import StatMech.SpinGlass.PowerLaw.MetricKernel
public import StatMech.SpinGlass.PowerLaw.MetricScores
public import StatMech.SpinGlass.PowerLaw.MetricWitness
public import StatMech.SpinGlass.PowerLaw.Rough

/-!
# Low-temperature order from local score and replacement data

Pei, *Power-law spin-glass order on positive-density sets without moment
assumptions*, Theorem 1 and its limiting consequence, conditional on local data.

All models here are finite. The constants precede the space and the ensemble.
The two witnesses are required only for their own block or block pair.
They need not be realized simultaneously. Deriving these witnesses for every
disorder law in the paper is a separate mathematical task.
-/

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Topology
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {d H g y b p a R : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]

/-- At log temperature parameter y = log β, a controls the local edge response,
p is the mask density, b is the log strength offset, R the cubic cost constant. -/
structure LocalData (μ : Law V) (d H g y b p a R : ℝ) : Prop where
  scores : ∀ t : ℝ, 0 ≤ t → ∀ A : Finset V, A.Nonempty →
    Narrow A ((H + 4) * exp (t / d)) →
    Nonempty (ScoreWitness μ A (a / (1 + exp (g*t-y))))
  masks : ∀ t : ℝ, 0 ≤ t → ∀ A B : Finset V, A.Nonempty → B.Nonempty →
    Narrow (A ∪ B) ((H + 4) * exp (t / d)) →
    Far A B (exp ((1 - slack g)*t / d)) →
    ∀ z : ℝ, z = b + y - g*t + (log (mass A) + log (mass B))/2 → 1 ≤ z →
    Nonempty (CrossWitness μ A B p z
      (R * (mass A * mass B * exp (3*y - 3*g*(1 - slack g)*t))))

theorem LocalData.estimates {μ : Law V} (h : LocalData μ d H g y b p a R)
    (hp : 0 < p) (ha : 0 < a) (hR : 0 < R) :
    Estimates μ d H g y b (6 / a + 40 / p + R) where
  terminal t ht A hA hw := by
    obtain ⟨s⟩ := h.scores t ht A hA hw
    refine (score_terminal hA (by positivity) s).trans ?_
    rw [div_div_eq_mul_div, mul_div_right_comm]
    gcongr
    linarith [show 0 < 40 / p by positivity]
  crossing t ht A B hA hB hw hf z hz hz' := by
    obtain ⟨s⟩ := h.masks t ht A B hA hB hw hf z hz hz'
    refine (witness_crossing hA hB hp hz' s).trans ?_
    rw [mul_add (6 / a + 40 / p + R)]
    have hm : 0 ≤ mass A := by unfold mass; positivity
    have hn : 0 ≤ mass B := by unfold mass; positivity
    have h₁ : 40/p ≤ 6/a + 40/p + R := by linarith [show 0 < 6 / a by positivity]
    have h₂ : R ≤ 6/a + 40/p + R := by
      linarith [show 0 < 6 / a by positivity, show 0 < 40 / p by positivity]
    refine add_le_add (mul_le_mul_of_nonneg_right h₁ ?_)
      (mul_le_mul_of_nonneg_right h₂ ?_) <;> positivity

/-- The finite-size rate, uniform in the metric space and in the spin law. -/
theorem finite_order (hd : 0 < d) (hH : 1 ≤ H) (hg : 1/2 < g) (hg' : g < 1)
    (b : ℝ) (hp : 0 < p) (ha : 0 < a) (hR : 0 < R) :
    ∃ β₀ A : ℝ, 1 < β₀ ∧ 0 < A ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [MetricSpace W]
        (e : Ensemble W) (β : ℝ), β₀ ≤ β → Geometry W d H →
        LocalData e.law d H g (log β) b p a R →
        1 - e.square ≤ A * (pop W ^ (-(1 / 2 : ℝ)) + log β ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨Y,A,hY,hA,h⟩ := metric_order hd hH hg hg' b
    (by positivity : 0 < 6 / a + 40 / p + R)
  refine ⟨exp Y,A,one_lt_exp_iff.mpr (by linarith),hA,?_⟩
  intro W _ _ _ _ e β hβ geo loc
  have hb : 0 < β := (exp_pos Y).trans_le hβ
  have hlog : Y ≤ log β := (le_log_iff_exp_le hb).mpr hβ
  have hn : 0 ≤ pop W := by unfold pop; positivity
  have hl : 0 ≤ log β := by linarith
  have hr : rate (log β) = log β ^ (-(1 / 4 : ℝ)) := by
    rw [rate, rpow_neg hl, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hl]
    norm_num
  rw [e.square_eq, rpow_neg hn, ← sqrt_eq_rpow, ← hr, add_comm]
  exact h _ _ hlog geo (loc.estimates hp ha hR)

/-- The joint limit and eventual positive lower limit at fixed β for every
sequence of finite spaces of growing population with uniform local data. -/
theorem order_limits (hd : 0 < d) (hH : 1 ≤ H) (hg : 1/2 < g) (hg' : g < 1)
    (hp : 0 < p) (ha : 0 < a) (hR : 0 < R)
    {W : ℕ → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Nonempty (W i)] [∀ i, MetricSpace (W i)]
    (e : ℝ → (i : ℕ) → Ensemble (W i))
    (hn : Tendsto (fun i ↦ pop (W i)) atTop atTop)
    (geo : ∀ i, Geometry (W i) d H)
    (loc : ∀ᶠ β : ℝ in atTop, ∀ i, LocalData (e β i).law d H g (log β) b p a R) :
    Tendsto (fun z : ℝ × ℕ ↦ (e z.1 z.2).square) (atTop ×ˢ atTop) (𝓝 1) ∧
      ∀ᶠ β in atTop, 0 < liminf (fun i ↦ (e β i).square) atTop := by
  obtain ⟨β₀,A,_,_,h⟩ := finite_order hd hH hg hg' b hp ha hR
  apply roughOrder_of_bound (fun β i ↦ (e β i).square) _ (C := A) hn
    (fun β i ↦ (e β i).square_le)
  filter_upwards [tendsto_fst.eventually ((eventually_ge_atTop β₀).and loc)] with z hz
  exact h _ _ hz.1 (geo _) (hz.2 _)

end StatMech.SpinGlass.PowerLaw.Metric
