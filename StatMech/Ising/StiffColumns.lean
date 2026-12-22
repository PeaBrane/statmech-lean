module

public import StatMech.Ising.StiffColumns.TwoSites
public import StatMech.Ising.StiffColumns.Rates
public import StatMech.Ising.StiffColumns.Scale
public import StatMech.Ising.StiffColumns.Overlap

/-! Correlations of an Ising spin glass on a strip decay when some columns are stiff.

A column of vertical couplings is stiff if most of its bonds are strong. Two neighboring stiff
columns take few shapes, and the horizontal couplings between two such shapes form a random sum
that is small for all of them at once. Flipping all columns to the right of such a pair then costs
little, so each pair gives a contraction factor. `integral_abs_corr_le` bounds the mean correlation
in terms of the probability of a stiff column. `exists_subexponential_length` deduces decay at a
length `e^{o(m)}` for couplings with a random unbounded scale in every column. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset Filter Topology
namespace StatMech.StiffColumns

/-- **Decay from stiff columns.** The horizontal couplings are independent and sub-Gaussian with
parameter `A`. The columns of vertical couplings are independent with a common law `μ`, which is
otherwise arbitrary and may depend on `m`. If `ε_s < 1/2`, then
`E |⟨σ_a σ_b⟩| ≤ 2 exp (-λ_m n)` with `λ_m = π_m(s, ρ)² exp (-(ω(s, ρ) + o(1)) m) / 64`
for sites in columns at distance `n`. The `o(1)` and the smallest `m` depend on `β`, `A`, `s`, `ρ`
only. -/
theorem integral_abs_corr_le {β : ℝ} (hβ : 0 < β) {A : ℝ≥0} (hA : 0 < A) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ∈ Set.Ico 0 1) (hε : wallFraction β A s < 1 / 2) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (closed : Bool)
      (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] (N : ℕ) (ν : Fin N → Fin m → Measure ℝ)
      [∀ x y, IsProbabilityMeasure (ν x y)], (∀ x y, HasSubgaussianMGF id (A ^ 2) (ν x y)) →
      ∀ a b : Site N m, ∫ J, |corr β closed J.1 J.2 a b| ∂disorder μ ν ≤
        2 * exp (-(stiffProb closed s ρ μ ^ 2 * exp (-(wallCost β A s ρ + δ m) * m) / 64 *
          |((a.1 : ℕ) : ℝ) - (b.1 : ℕ)|)) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  set ε := wallFraction β A s with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef, wallFraction]
    positivity
  set C := 2 * ((1 - ε) / ε) with hC
  set h := binEntropy ε + ρ * log 2 with hh
  have hh0 : 0 ≤ h :=
    add_nonneg (binEntropy_nonneg hε0.le (by linarith)) (mul_nonneg hρ.1 (log_pos one_lt_two).le)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (eventually_small C)
  refine ⟨rateError β A s ρ, tendsto_rateError β A s ρ, m₀, ?_⟩
  intro m hm closed μ _ N ν _ hν
  obtain ⟨hm1, hm2, hm3⟩ := hm₀ m hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsq : √(m : ℝ) * √(m : ℝ) = m := mul_self_sqrt hmpos.le
  have hsqpos : 0 < √(m : ℝ) := sqrt_pos.2 hmpos
  set k := ⌈ε * m⌉₊ with hk
  set v := β * A * m * √(6 * (h + (√m)⁻¹)) with hv
  have hv0 : 0 ≤ v := by positivity
  have hrate : -2 * v = -(wallCost β A s ρ + rateError β A s ρ m) * m := by
    rw [hv, wallCost, rateError]
    ring
  have hq : 2 ^ m * exp (4 * β * (3 * A * m) - β * (2 * s * k)) ≤ 1 / 4 := by
    have h1 : (6 * A + 1 / β) * m ≤ s * k := by
      have h2 : s * (ε * m) ≤ s * k := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hs.le
      have h3 : s * (ε * m) = (6 * A + 1 / β) * m := by
        rw [hεdef, wallFraction]
        field_simp
      linarith
    have h4 : β * ((6 * A + 1 / β) * m) = 6 * β * A * m + m := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h1 hβ.le
    have h6 : (2 : ℝ) ^ m ≤ exp m := by
      rw [← mul_one (m : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp (1 : ℝ)]) _
    calc 2 ^ m * exp (4 * β * (3 * A * m) - β * (2 * s * k)) ≤ exp m * exp (-2 * m) := by
          refine mul_le_mul h6 (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le
          linarith
      _ = exp (-m) := by rw [← exp_add]; congr 1; ring
      _ ≤ 1 / 4 := hm2
  have hM (w : Fin m → ℝ) (hw : Stiff closed s ρ w) :
      (#(shapes closed s k w) : ℝ) ≤ C * exp (m * h) :=
    card_shapes_le_exp hs hε0 hε hw (Nat.ceil_lt_add_one (by positivity)).le
  have hsmall : 3 * exp (-m) + (C * exp (m * h)) ^ 2 *
      (2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2)))) ≤ 1 / 2 := by
    have h1 : (v / β) ^ 2 / (2 * (m * A ^ 2)) = 3 * m * h + 3 * √m := by
      have h2 : v / β = A * m * √(6 * (h + (√m)⁻¹)) := by rw [hv]; field_simp
      rw [h2, mul_pow, sq_sqrt (by positivity)]
      have h3 : (m : ℝ) * (√m)⁻¹ = √m := by
        rw [← div_eq_mul_inv, div_eq_iff hsqpos.ne', hsq]
      have h4 : (A * m : ℝ) ^ 2 * (6 * (h + (√m)⁻¹)) / (2 * (m * A ^ 2)) =
          3 * (m * h + m * (√m)⁻¹) := by field_simp; ring
      rw [h4, h3]
      ring
    have h5 : (C * exp (m * h)) ^ 2 * (2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2)))) ≤
        2 * C ^ 2 * exp (-(3 * √m)) := by
      rw [neg_div, h1, mul_pow, ← exp_nat_mul]
      calc C ^ 2 * exp ((2 : ℕ) * (m * h)) * (2 * exp (-(3 * m * h + 3 * √m))) =
            2 * C ^ 2 * exp ((2 : ℕ) * (m * h) + -(3 * m * h + 3 * √m)) := by
            rw [exp_add]
            ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
            push_cast
            nlinarith [mul_nonneg hmpos.le hh0]
    linarith
  set P := stiffProb closed s ρ μ with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hP1 : P ≤ 1 := measureReal_le_one
  set x := exp (-2 * v) * P ^ 2 / 4 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 4 := by
    have h1 : exp (-2 * v) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h2 : P ^ 2 ≤ 1 := pow_le_one₀ hP0 hP1
    have h3 : exp (-2 * v) * P ^ 2 ≤ 1 := by nlinarith [exp_pos (-2 * v)]
    linarith
  have key (a b : Site N m) (hab : (a.1 : ℕ) ≤ b.1) :
      ∫ J, |corr β closed J.1 J.2 a b| ∂disorder μ ν ≤ 2 * exp (-(P ^ 2 *
        exp (-(wallCost β A s ρ + rateError β A s ρ m) * m) / 64 *
          |((a.1 : ℕ) : ℝ) - (b.1 : ℕ)|)) := by
    refine (integral_abs_corr_le_pow hβ hs hv0 hA hq hM hsmall μ ν hν a b).trans
      ((pow_le_two_mul_exp hx0 hx1 _).trans ?_)
    rw [← hrate, abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast hab),
      Nat.cast_sub hab]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (by rw [sub_nonneg]; exact_mod_cast hab)
    rw [hx]
    nlinarith [mul_nonneg (exp_pos (-2 * v)).le (sq_nonneg P)]
  intro a b
  rcases le_total (a.1 : ℕ) b.1 with hab | hab
  · exact key a b hab
  · simp_rw [corr_comm β closed _ _ a b]
    rw [abs_sub_comm]
    exact key b a hab

/-- Decay of the mean correlations at the length `ℓ` on all strips with columns of `m` sites. -/
def DecaysAt (β : ℝ) (A : ℝ≥0) (τ κ : Measure ℝ) (m : ℕ) (ℓ : ℝ) : Prop :=
  ∀ (closed : Bool) (N : ℕ) (ν : Fin N → Fin m → Measure ℝ) [∀ x y, IsProbabilityMeasure (ν x y)],
    (∀ x y, HasSubgaussianMGF id (A ^ 2) (ν x y)) →
      ∀ a b : Site N m, ∫ J, |corr β closed J.1 J.2 a b| ∂disorder (scaledLaw τ κ m) ν ≤
        2 * exp (-(|((a.1 : ℕ) : ℝ) - (b.1 : ℕ)| / ℓ))

/-- For every `t > 0` the correlations decay at the length `e^{t m}` once `m` is large. -/
theorem eventually_decaysAt {β : ℝ} (hβ : 0 < β) {A : ℝ≥0} (hA : 0 < A) (τ κ : Measure ℝ)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure κ] (hκ : κ {0} = 0) (hτ : ∀ t, 0 < τ (Set.Ici t))
    {t : ℝ} (ht : 0 < t) : ∀ᶠ m : ℕ in atTop, DecaysAt β A τ κ m (exp (t * m)) := by
  have h1 : Tendsto (wallFraction β A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨s, hs1, hsε, hsω⟩ := ((eventually_gt_atTop 1).and
    ((h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((tendsto_wallCost β A).eventually_lt_const (half_pos ht)))).exists
  have hs : 0 < s := zero_lt_one.trans hs1
  have hρ : 0 < 1 / s := by positivity
  obtain ⟨δ, hδ, hδκ⟩ := exists_small_interval hκ (half_pos hρ)
  obtain ⟨e, he, m₀, hC⟩ := integral_abs_corr_le hβ hA hs
    ⟨hρ.le, (div_lt_one hs).2 hs1⟩ hsε
  set c := τ.real (Set.Ici (s / δ)) / 2 with hc
  have hc0 : 0 < c := half_pos (ENNReal.toReal_pos (hτ _).ne' (measure_ne_top _ _))
  have h2 : Tendsto (fun m : ℕ ↦ t / 4 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop m₀, he.eventually_le_const (by positivity : 0 < t / 4),
    h2.eventually_ge_atTop (-log (c ^ 2 / 64))] with m hm hem hlog closed N ν _ hν a b
  refine (hC m hm closed (scaledLaw τ κ m) N ν hν a b).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) two_pos.le
  rw [div_eq_inv_mul, ← exp_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hπ : c ≤ stiffProb closed s (1 / s) (scaledLaw τ κ m) :=
    le_stiffProb_scaledLaw hs hδ hρ hδκ closed m
  calc exp (-(t * m)) ≤ exp (log (c ^ 2 / 64) + -(wallCost β A s (1 / s) + e m) * m) := by
        refine exp_le_exp.2 ?_
        have h3 : (wallCost β A s (1 / s) + e m) * m ≤ (t / 2 + t / 4) * m :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
    _ = c ^ 2 * exp (-(wallCost β A s (1 / s) + e m) * m) / 64 := by
        rw [exp_add, exp_log (by positivity)]
        ring
    _ ≤ _ := by gcongr

/-- **Decay for one fixed law.** Let the vertical couplings be `S_x ζ_{x,y}` with a fixed law:
`ζ ≠ 0` almost surely, and the scale `S` is unbounded. Then correlations decay at a length
`ℓ_m = e^{o(m)}`, on average over the disorder, and the squared overlap of two replicas is at most
`4 (1 + ℓ_m)/N` on average. So there is no spin-glass order on strips of length `N` with
`N/ℓ_m → ∞`. -/
theorem exists_subexponential_length {β : ℝ} (hβ : 0 < β) {A : ℝ≥0} (hA : 0 < A) (τ κ : Measure ℝ)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure κ] (hκ : κ {0} = 0)
    (hτ : ∀ t, 0 < τ (Set.Ici t)) :
    ∃ ℓ : ℕ → ℝ, (∀ m, 0 < ℓ m) ∧ Tendsto (fun m ↦ log (ℓ m) / m) atTop (𝓝 0) ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (closed : Bool) (N : ℕ) (ν : Fin N → Fin m → Measure ℝ)
      [∀ x y, IsProbabilityMeasure (ν x y)], (∀ x y, HasSubgaussianMGF id (A ^ 2) (ν x y)) →
      (∀ a b : Site N m, ∫ J, |corr β closed J.1 J.2 a b| ∂disorder (scaledLaw τ κ m) ν ≤
        2 * exp (-(|((a.1 : ℕ) : ℝ) - (b.1 : ℕ)| / ℓ m))) ∧
      ∫ J, overlapSq β closed J.1 J.2 ∂disorder (scaledLaw τ κ m) ν ≤ 4 * (1 + ℓ m) / N := by
  obtain ⟨φ, hφ, m₀, h⟩ := exists_slow_index fun j : ℕ ↦
    eventually_decaysAt hβ hA τ κ hκ hτ (Nat.one_div_pos_of_nat (n := j))
  refine ⟨fun m ↦ exp (1 / ((φ m : ℝ) + 1) * m), fun m ↦ exp_pos _, ?_, m₀, ?_⟩
  · refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [log_exp, mul_div_assoc, div_self hm', mul_one]
    rfl
  · intro m hm closed N ν _ hν
    have h1 := h m hm closed N ν hν
    exact ⟨h1, integral_overlapSq_le β closed (exp_pos _) _ h1⟩

end StatMech.StiffColumns
