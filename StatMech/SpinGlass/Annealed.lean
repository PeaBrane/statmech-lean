module

public import StatMech.SpinGlass.Observable
public import StatMech.Probability.LogConcave

/-!
# Exponential moments of one sample at fixed pins

At fixed pins, draw the couplings and then one Gibbs sample. After gauging, the couplings have a
density that is the product density times a reciprocal partition function, which is log-concave.
Concentration for this density and bounded differences for the fair spins give a Gaussian bound on
the logarithmic moments of spatial averages. The bound and the center do not depend on the pins, and
the variance does not depend on the temperature.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

theorem continuous_link_update (Λ : Finset ι) (a : ↥Λ → Bool) (e : ι × ↥D) :
    Continuous fun σ : ι → Bool ↦ link (updateFinset σ Λ a) e := by
  have h (x : ι) : Continuous fun σ : ι → Bool ↦ updateFinset σ Λ a x := by
    by_cases hx : x ∈ Λ
    · simp only [updateFinset, dite_eq_left hx]
      exact continuous_const
    · simp only [updateFinset, dite_eq_right hx]
      exact continuous_apply x
  exact (continuous_of_discreteTopology (f := fun z : Bool × Bool ↦
    if z.1 = z.2 then (1 : ℝ) else -1)).comp ((h e.1).prodMk (h (e.1 + e.2)))

/-- The conditional probability of a pattern is continuous in the couplings and the pins. -/
@[fun_prop]
theorem continuous_prob (β : ℝ) (Λ : Finset ι) (a : ↥Λ → Bool) :
    Continuous fun ω : Config D ↦ ((model ω.1).weights β Λ ω.2).prob a := by
  have hm (b : ↥Λ → Bool) :
      Continuous fun ω : Config D ↦ ((model ω.1).weights β Λ ω.2).mass b := by
    simp only [weights_mass]
    exact (continuous_const.mul (continuous_finsetSum _ fun e _ ↦
      ((continuous_apply e).comp continuous_fst).mul
        ((continuous_link_update Λ b e).comp continuous_snd))).rexp
  exact ((continuous_finsetSum _ fun b _ ↦ hm b).inv₀ fun ω ↦
    ((model ω.1).weights β Λ ω.2).total_pos.ne').mul (hm a)

theorem prob_le_one {Ω : Type*} [Fintype Ω] (w : Weight Ω) (x : Ω) : w.prob x ≤ 1 :=
  (single_le_sum (fun y _ ↦ w.prob_nonneg y) (mem_univ x)).trans_eq w.sum_prob

/-- The exponent of the sample `c` relative to the plus sample, a linear form in the couplings. -/
def form (D : Finset ι) (β : ℝ) (Λ : Finset ι) (c : ↥Λ → Bool) :
    (↥(touching D Λ) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e : ↥(touching D Λ), (β * (link (updateFinset plus Λ c) e.val - 1)) • LinearMap.proj e

/-- The plus weight is the reciprocal of a sum of exponentials of linear forms. -/
theorem plusWeight_eq (β : ℝ) (Λ : Finset ι) (K : ι × ↥D → ℝ) :
    plusWeight β Λ K = (∑ c, Real.exp (form D β Λ c ((touching D Λ).restrict K)))⁻¹ := by
  have h (c : ↥Λ → Bool) : Real.exp (form D β Λ c ((touching D Λ).restrict K)) =
      (Real.exp (β * ∑ e ∈ touching D Λ, K e))⁻¹ * ((model K).weights β Λ plus).mass c := by
    rw [weights_mass, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    simp only [form, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      restrict_def]
    rw [sum_coe_sort (touching D Λ) fun e ↦ β * (link (updateFinset plus Λ c) e - 1) * K e,
      ← mul_neg, ← mul_add, ← sum_neg_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun e _ ↦ by ring
  unfold plusWeight Weight.prob Weight.total
  simp only [h]
  rw [← mul_sum, mul_inv, inv_inv, weights_mass, update_plus, mul_comm]
  simp only [link_plus, mul_one]

variable {γ : Measure ℝ} [IsProbabilityMeasure γ]

omit [AddCommGroup ι] [DecidableEq ι] in
theorem integral_restrict (T : Finset (ι × ↥D)) {φ : (↥T → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ K, φ (T.restrict K) ∂(disorder D γ) = ∫ y, φ y ∂(Measure.pi fun _ : ↥T ↦ γ) :=
  integral_restrict_infinitePi (μ := fun _ : ι × ↥D ↦ γ) hφ.aestronglyMeasurable

variable {f : Config D → ℝ} {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ} {I Λ : Finset ι}

/-- The average observed in the gauged sample `a`, as a function of the couplings that meet `Λ`. -/
def gauged (f : Config D → ℝ) (I Λ : Finset ι) (a : ↥Λ → Bool)
    (y : ↥(touching D Λ) → ℝ) : ℝ :=
  average f I (twist (updateFinset plus Λ a) (updateFinset 0 (touching D Λ) y),
    updateFinset plus Λ a)

/-- The density of the gauged couplings that meet `Λ`, relative to the product law. -/
def gaugeDensity (D : Finset ι) (β : ℝ) (Λ : Finset ι) (y : ↥(touching D Λ) → ℝ) : ℝ :=
  2 ^ #Λ * (∑ c, Real.exp (form D β Λ c y))⁻¹

theorem continuous_gaugeDensity (β : ℝ) (Λ : Finset ι) : Continuous (gaugeDensity D β Λ) := by
  refine continuous_const.mul (Continuous.inv₀ (continuous_finsetSum _ fun c _ ↦
    (LinearMap.continuous_of_finiteDimensional _).rexp) fun y ↦ ?_)
  exact (sum_pos (fun c _ ↦ Real.exp_pos _) univ_nonempty).ne'

theorem isLogConcave_gaugeDensity (β : ℝ) (Λ : Finset ι) :
    OAI.LeanBlast.KLS.IsLogConcaveFunction (gaugeDensity D β Λ) :=
  (isLogConcaveFunction_inv_sum_exp (form D β Λ)).const_mul (by positivity)

theorem gaugeDensity_restrict (β : ℝ) (Λ : Finset ι) (J : ι × ↥D → ℝ) :
    gaugeDensity D β Λ ((touching D Λ).restrict J) = 2 ^ #Λ * plusWeight β Λ J := by
  rw [plusWeight_eq, gaugeDensity]

theorem plusWeight_le_one (β : ℝ) (Λ : Finset ι) (J : ι × ↥D → ℝ) : plusWeight β Λ J ≤ 1 :=
  prob_le_one _ _

theorem gaugeDensity_le (β : ℝ) (Λ : Finset ι) (y : ↥(touching D Λ) → ℝ) :
    gaugeDensity D β Λ y ≤ 2 ^ #Λ := by
  have h : (touching D Λ).restrict (updateFinset (0 : ι × ↥D → ℝ) (touching D Λ) y) = y := by
    funext e
    simp [updateFinset]
  rw [← h, gaugeDensity_restrict]
  exact mul_le_of_le_one_right (by positivity) (plusWeight_le_one β Λ _)

namespace IsTest

theorem continuous_gauged (h : IsTest f B S M K) (I Λ : Finset ι) (a : ↥Λ → Bool) :
    Continuous (gauged f I Λ a) := by
  refine (h.continuous_average I).comp (Continuous.prodMk ?_ continuous_const)
  refine continuous_pi fun e ↦ Continuous.mul ?_ continuous_const
  by_cases he : e ∈ touching D Λ
  · simp only [updateFinset, dite_eq_left he]
    exact continuous_apply _
  · simp only [updateFinset, dite_eq_right he]
    exact continuous_const

theorem gauged_restrict (h : IsTest f B S M K) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ)
    (a : ↥Λ → Bool) (J : ι × ↥D → ℝ) :
    gauged f I Λ a ((touching D Λ).restrict J) =
      average f I (twist (updateFinset plus Λ a) J, updateFinset plus Λ a) := by
  refine h.inside_average hI _ _ (fun e he _ ↦ ?_) fun _ _ ↦ rfl
  have : e ∈ touching D Λ := mem_touching.mpr (.inl he)
  simp [twist, updateFinset, this]

variable [Countable ι]

/-- The annealed mean of a function of the average, in gauged variables. -/
theorem integral_pinned_average (h : IsTest f B S M K) (hγ : γ.map (fun x ↦ -x) = γ)
    (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (β : ℝ) (τ : ι → Bool) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    {C : ℝ} (hC : ∀ ω, |Φ (average f I ω)| ≤ C) :
    ∫ J, pinned β Λ (fun ω ↦ Φ (average f I ω)) J τ ∂(disorder D γ) =
      ((2 : ℝ) ^ #Λ)⁻¹ * ∑ a, ∫ y, gaugeDensity D β Λ y * Φ (gauged f I Λ a y)
        ∂(Measure.pi fun _ : ↥(touching D Λ) ↦ γ) := by
  have hin := h.inside_average hI
  have hin' : Inside Λ fun ω ↦ Φ (average f I ω) := fun ω ω' h1 h2 ↦ congrArg Φ (hin ω ω' h1 h2)
  rw [integral_pinned hγ, mul_sum]
  · refine sum_congr rfl fun a _ ↦ ?_
    have hm : Measurable fun y ↦ gaugeDensity D β Λ y * Φ (gauged f I Λ a y) :=
      ((continuous_gaugeDensity β Λ).mul (hΦ.comp (h.continuous_gauged I Λ a))).measurable
    rw [← integral_restrict _ hm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun J ↦ ?_)
    simp only [gaugeDensity_restrict, h.gauged_restrict hI, hin'.gauge]
    rw [← mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  · intro a
    have hc : Continuous fun J : ι × ↥D → ℝ ↦ ((model J).weights β Λ τ).prob a *
        Φ (average f I (J, updateFinset τ Λ a)) :=
      ((continuous_prob β Λ a).comp (continuous_id.prodMk continuous_const)).mul
        (hΦ.comp ((h.continuous_average I).comp (continuous_id.prodMk continuous_const)))
    refine Integrable.of_bound hc.measurable.aestronglyMeasurable C (.of_forall fun J ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Weight.prob_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prob_le_one _ _)).trans (hC _)

theorem integral_gaugeDensity (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) (Λ : Finset ι) :
    ∫ y, gaugeDensity D β Λ y ∂(Measure.pi fun _ : ↥(touching D Λ) ↦ γ) = 1 := by
  have h0 : IsTest (fun _ : Config D ↦ (0 : ℝ)) ∅ ∅ 0 0 :=
    ⟨by simp, by simp, by simp, by simp⟩
  have h := h0.integral_pinned_average (I := ∅) (Λ := Λ) hγ (by simp) β plus
    (Φ := fun _ ↦ 1) continuous_const (C := 1) (by simp)
  have h1 (J : ι × ↥D → ℝ) : pinned β Λ (fun _ ↦ (1 : ℝ)) J plus = 1 := by
    simp [pinned_eq, Weight.sum_prob]
  simp only [h1, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const, card_univ,
    nsmul_eq_mul] at h
  rw [show (Fintype.card (↥Λ → Bool) : ℝ) = 2 ^ #Λ by simp,
    inv_mul_cancel_left₀ (by positivity)] at h
  exact h.symm

/-- **Exponential moments at fixed pins.** The single-bond law is even with curvature `ρ > 0`. Draw
the couplings, then one Gibbs sample in `Λ` with pins `τ`. The spatial average of a test over a set
`I` whose translates stay in `Λ` has the exponential moments of a Gaussian of variance
`(|B| K² / ρ + |S|² M²) / |I|` around its mean with plus pins. This holds for every `τ` and `β`. -/
theorem integral_exp_le {p : ℝ → ℝ} {ρ : ℝ} (h : IsTest f B S M K) (hp : IsLaw γ p ρ)
    (hρ : 0 < ρ) (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ)
    (hI0 : I.Nonempty) (β : ℝ) (τ : ι → Bool) (t : ℝ) :
    ∫ J, pinned β Λ (fun ω ↦ Real.exp (t * average f I ω)) J τ ∂(disorder D γ) ≤
      Real.exp (t * ∫ J, pinned β Λ (average f I) J plus ∂(disorder D γ)) *
        Real.exp (t ^ 2 * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I)) := by
  have hn : (0 : ℝ) < #I := Nat.cast_pos.mpr hI0.card_pos
  have hexp (ω : Config D) : |Real.exp (t * average f I ω)| ≤ Real.exp (|t| * M) := by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.abs_average_le I ω) (abs_nonneg t)
  set π := Measure.pi fun _ : ↥(touching D Λ) ↦ γ
  let m (a : ↥Λ → Bool) : ℝ := ∫ y, gaugeDensity D β Λ y * gauged f I Λ a y ∂π
  have hcenter : ∫ J, pinned β Λ (average f I) J plus ∂(disorder D γ) =
      ((2 : ℝ) ^ #Λ)⁻¹ * ∑ a, m a :=
    h.integral_pinned_average hγ hI β plus continuous_id (h.abs_average_le I)
  have hone := integral_gaugeDensity (D := D) hγ β Λ
  -- concentration over the gauged couplings
  have h1 (a : ↥Λ → Bool) : ∫ y, gaugeDensity D β Λ y * Real.exp (t * gauged f I Λ a y) ∂π ≤
      Real.exp (t * m a) * Real.exp (t ^ 2 * (|K| * √(#B / #I)) ^ 2 / (2 * ρ)) := by
    refine hp.tilted_integral_exp_le hρ (isLogConcave_gaugeDensity β Λ)
      (continuous_gaugeDensity β Λ).measurable (gaugeDensity_le β Λ) hone
      (h.continuous_gauged I Λ a).measurable (M := M) (fun y ↦ h.abs_average_le I _)
      (fun y y' ↦ ?_) t
    refine (h.average_lipschitz (touching D Λ) (fun x hx e he ↦ mem_touching.mpr
      (.inl (hI x hx _ (h.ends e he).1))) _ _ _).trans_eq ?_
    rw [← sum_coe_sort (touching D Λ)]
    congr 2
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [twist, updateFinset, coe_mem, dite_true]
    rw [← sub_mul, mul_pow, sq (link _ _), link_mul_self, mul_one]
  -- bounded differences over the fair spins
  have hint (a : ↥Λ → Bool) : Integrable (fun y ↦ gaugeDensity D β Λ y * gauged f I Λ a y) π := by
    refine Integrable.of_bound ((continuous_gaugeDensity β Λ).mul
      (h.continuous_gauged I Λ a)).measurable.aestronglyMeasurable (2 ^ #Λ * M)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((isLogConcave_gaugeDensity β Λ).nonnegative y)]
    exact mul_le_mul (gaugeDensity_le β Λ y) (h.abs_average_le I _) (abs_nonneg _) (by positivity)
  have hdens : Integrable (gaugeDensity D β Λ) π :=
    .of_integral_ne_zero (by rw [hone]; exact one_ne_zero)
  have h2 (a : ↥Λ → Bool) (i : ↥Λ) (b : Bool) :
      |m (update a i b) - m a| ≤ 2 * M / #I * hits S I i := by
    have hdiff (y : ↥(touching D Λ) → ℝ) :
        |gauged f I Λ (update a i b) y - gauged f I Λ a y| ≤ 2 * M / #I * hits S I i := by
      refine h.average_flip I (i := i.val) (fun x hx ↦ ?_) _
      by_cases hxΛ : x ∈ Λ
      · have : (⟨x, hxΛ⟩ : ↥Λ) ≠ i := fun e ↦ hx (congrArg Subtype.val e)
        simp [updateFinset, hxΛ, update_of_ne this]
      · simp [updateFinset, hxΛ]
    change |∫ y, _ ∂π - ∫ y, _ ∂π| ≤ _
    rw [← integral_sub (hint _) (hint _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hdens.mul_const (2 * M / #I * hits S I i))
      (.of_forall fun y ↦ ?_)).trans_eq (by rw [integral_mul_const, hone, one_mul])
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg ((isLogConcave_gaugeDensity β Λ).nonnegative y)]
    exact mul_le_mul_of_nonneg_left (hdiff y) ((isLogConcave_gaugeDensity β Λ).nonnegative y)
  have h3 := sum_exp_le h2 t
  rw [Fintype.card_coe] at h3
  rw [h.integral_pinned_average hγ hI β τ (Φ := fun x ↦ Real.exp (t * x)) (by fun_prop) hexp,
    hcenter]
  have h4 : ∑ i : ↥Λ, (2 * M / #I * hits S I i) ^ 2 ≤ 4 * M ^ 2 * (#S : ℝ) ^ 2 / #I := by
    simp only [mul_pow]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_hits_sq_le S I Λ) (by positivity)).trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ ((2 : ℝ) ^ #Λ)⁻¹ * ∑ a, Real.exp (t * m a) *
        Real.exp (t ^ 2 * (|K| * √(#B / #I)) ^ 2 / (2 * ρ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ h1 a) (by positivity)
    _ = ((2 : ℝ) ^ #Λ)⁻¹ * (∑ a, Real.exp (t * m a)) *
        Real.exp (t ^ 2 * (|K| * √(#B / #I)) ^ 2 / (2 * ρ)) := by rw [← sum_mul, mul_assoc]
    _ ≤ Real.exp (t * (((2 : ℝ) ^ #Λ)⁻¹ * ∑ a, m a)) *
        Real.exp (t ^ 2 * (∑ i : ↥Λ, (2 * M / #I * hits S I i) ^ 2) / 8) *
        Real.exp (t ^ 2 * (|K| * √(#B / #I)) ^ 2 / (2 * ρ)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
      calc
        _ ≤ t ^ 2 * (4 * M ^ 2 * (#S : ℝ) ^ 2 / #I) / 8 +
            t ^ 2 * (K ^ 2 * (#B / #I)) / (2 * ρ) := by linarith
        _ = _ := by field_simp; ring

end IsTest
end StatMech.SpinGlass
