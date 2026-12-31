module

public import StatMech.SpinGlass.ReplicaVariance
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp

/-!
# Independent masks at a crossing

In the crossing argument adapted from ChatGPT and Chan (QRS df3c65a, §8), keep just the
selected component of each bond. Hoeffding's lemma and a finite exponential moment
bound control the loss uniformly over both replicas, even for a mask-dependent prior.
The Gaussian positivity and single-bond replacement bounds remain inputs.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace StatMech.SpinGlass.PowerLaw.CrossMask

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Signs on the two sides of the crossing. -/
abbrev Spins (A B : Type*) := (A → Bool) × (B → Bool)

def bit (b : Bool) : ℝ := if b then 1 else 0

def rankOne (s : Spins A B) (e : A × B) : ℝ :=
  Tilt.sign (s.1 e.1) * Tilt.sign (s.2 e.2)

def productOverlap (s t : Spins A B) : ℝ :=
  siteOverlap s.1 t.1 * siteOverlap s.2 t.2

/-- The Gaussian label uses the full number of potential bonds in the denominator. -/
def label (I : A × B → Bool) (s : Spins A B) (e : A × B) : ℝ :=
  bit (I e) * rankOne s e / Real.sqrt (Fintype.card A * (Fintype.card B : ℝ))

def covariance (I : A × B → Bool) (s t : Spins A B) : ℝ :=
  ∑ e, label I s e * label I t e

def signedSum (p : ℝ) (I : A × B → Bool) (u : Spins A B) : ℝ :=
  ∑ e, (bit (I e) - p) * rankOne u e

/-- Maximum absolute discrepancy over all rank-one sign tests. -/
def discrepancy (p : ℝ) (I : A × B → Bool) : ℝ :=
  (⨆ u, |signedSum p I u|) / (Fintype.card A * (Fintype.card B : ℝ))

theorem covariance_eq (I : A × B → Bool) (s t : Spins A B) :
    covariance I s t = (∑ e, bit (I e) * (rankOne s e * rankOne t e)) /
      (Fintype.card A * (Fintype.card B : ℝ)) := by
  unfold covariance label
  rw [sum_div]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  cases h : I e <;> simp [bit]

theorem label_sq_le_one [Nonempty A] [Nonempty B] (I : A × B → Bool) (s : Spins A B) :
    (∑ e, label I s e ^ 2) ≤ 1 := by
  simp_rw [sq]
  change covariance I s s ≤ 1
  rw [covariance_eq, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ _ : A × B, (1 : ℝ) := by
      refine sum_le_sum fun e _ ↦ ?_
      unfold rankOne
      cases I e <;> cases s.1 e.1 <;> cases s.2 e.2 <;> norm_num [bit, Tilt.sign]
    _ = _ := by simp [Fintype.card_prod]

theorem covariance_sub (p : ℝ) (I : A × B → Bool) (s t : Spins A B) :
    covariance I s t - p * productOverlap s t =
      signedSum p I (fun x ↦ s.1 x ^^ t.1 x, fun y ↦ s.2 y ^^ t.2 y) /
        (Fintype.card A * (Fintype.card B : ℝ)) := by
  have h : productOverlap s t =
      (∑ e, rankOne s e * rankOne t e) / (Fintype.card A * (Fintype.card B : ℝ)) := by
    unfold productOverlap siteOverlap
    rw [div_mul_div_comm, Fintype.sum_prod_type, sum_mul]
    simp only [mul_sum, rankOne]
    exact congrArg (· / (Fintype.card A * (Fintype.card B : ℝ)))
      (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _)
  rw [covariance_eq, h, ← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  unfold signedSum
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [rankOne, Tilt.sign_xor]
  ring

theorem abs_covariance_sub_le (p : ℝ) (I : A × B → Bool) (s t : Spins A B) :
    |covariance I s t - p * productOverlap s t| ≤ discrepancy p I := by
  rw [covariance_sub, abs_div, abs_of_nonneg (by positivity :
    0 ≤ Fintype.card A * (Fintype.card B : ℝ))]
  exact div_le_div_of_nonneg_right
    (le_ciSup (Set.finite_range (fun u ↦ |signedSum p I u|)).bddAbove
      (fun x ↦ s.1 x ^^ t.1 x, fun y ↦ s.2 y ^^ t.2 y)) (by positivity)

variable [DecidableEq A] [DecidableEq B]

/-- The negative product overlap is an admissible fixed test for replacement. -/
theorem product_test_bound [Nonempty A] [Nonempty B] (s t : Spins A B) :
    |max 0 (-productOverlap s t)| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ((neg_le_abs _).trans ?_)
  rw [productOverlap, abs_mul]
  exact (mul_le_mul (ReplicaVariance.abs_siteOverlap_le_one _ _)
    (ReplicaVariance.abs_siteOverlap_le_one _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Pointwise in the mask, the same arbitrary weight supplies both replicas. -/
theorem pairMean_le (p : ℝ) (I : A × B → Bool) (w : Weight (Spins A B)) :
    p * ReplicaVariance.pairMean w (fun s t ↦ max 0 (-productOverlap s t)) ≤
      ReplicaVariance.pairMean w (fun s t ↦ max 0 (-covariance I s t)) + discrepancy p I := by
  have h (s t : Spins A B) : p * max 0 (-productOverlap s t) ≤
      max 0 (-covariance I s t) + discrepancy p I := by
    have hd := abs_covariance_sub_le p I s t
    have hn := (abs_nonneg _).trans hd
    have hu := (le_abs_self _).trans hd
    rcases max_choice 0 (-productOverlap s t) with he | he <;> rw [he]
    · rw [mul_zero]
      exact add_nonneg (le_max_left _ _) hn
    linarith only [hu, le_max_right (0 : ℝ) (-covariance I s t)]
  have lift (f g : Spins A B → ℝ) (hf : ∀ t, p * f t ≤ g t + discrepancy p I) :
      p * w.expect f ≤ w.expect g + discrepancy p I := by
    have hl := w.expect_mono (f := fun t ↦ p • f t) (g := fun t ↦ g t + discrepancy p I) hf
    rwa [w.expect_smul, w.expect_add, w.expect_const, smul_eq_mul] at hl
  exact lift _ _ fun s ↦ lift _ _ (h s)

section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Real

/-- Exponential moment bound for the maximum. The tests need not be independent.
The parameter `t` is chosen to balance the variance term against the number of tests. -/
theorem integral_max_abs_le {S : Type*} [Fintype S] [Nonempty S]
    (X : S → Ω → ℝ) {c : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) c P)
    {k : ℕ} (hk : 0 < k) (hcard : Fintype.card S = 2 ^ k)
    {t : ℝ} (ht : 0 < t) (hbalance : (c : ℝ) * t ^ 2 = k) :
    t * (∫ ω, ⨆ i, |X i ω| ∂P) ≤ 3 * k := by
  let F (i : S) (ω : Ω) := exp (t * X i ω) + exp (-t * X i ω)
  have hi (i : S) : Integrable (F i) P :=
    ((hX i).integrable_exp_mul t).add ((hX i).integrable_exp_mul (-t))
  have hf (i : S) : (∫ ω, F i ω ∂P) ≤ 2 * exp ((k : ℝ) / 2) := by
    unfold F
    rw [integral_add ((hX i).integrable_exp_mul t) ((hX i).integrable_exp_mul (-t)), two_mul]
    have h := add_le_add ((hX i).mgf_le t) ((hX i).mgf_le (-t))
    rwa [neg_sq, hbalance] at h
  have hsum : (∫ ω, ∑ i, F i ω ∂P) ≤ exp (3 * k) := by
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine (sum_le_sum fun i _ ↦ hf i).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    calc
      _ ≤ exp 1 ^ k * (exp 1 * exp ((k : ℝ) / 2)) := by gcongr
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
  have hmax (ω : Ω) : t * (⨆ i, |X i ω|) ≤
      (3 * k - 1) + exp (-(3 * k)) * ∑ i, F i ω := by
    obtain ⟨i, hi'⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |X i ω|)
    rw [← hi']
    have he : exp (t * |X i ω|) ≤ F i ω := by
      unfold F
      rcases abs_choice (X i ω) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (exp_pos _).le
      rw [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
    have ha := add_one_le_exp (-(3 * k) + t * |X i ω|)
    rw [exp_add] at ha
    have hb := he.trans (single_le_sum (f := fun j ↦ F j ω)
      (fun j _ ↦ by unfold F; positivity) (mem_univ i))
    linarith only [ha, mul_le_mul_of_nonneg_left hb (exp_pos (-(3 * k))).le]
  have hnn (ω : Ω) : 0 ≤ t * (⨆ i, |X i ω|) := by
    obtain ⟨i, hi'⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |X i ω|)
    rw [← hi']
    positivity
  have hint := (integrable_finsetSum univ fun i _ ↦ hi i).const_mul (exp (-(3 * k)))
  have hu := integral_mono_of_nonneg (ae_of_all P hnn)
    ((integrable_const (3 * (k : ℝ) - 1)).add hint) (ae_of_all P hmax)
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul, integral_add (integrable_const _) hint, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hu
  have he := mul_le_mul_of_nonneg_left hsum (exp_pos (-(3 * k))).le
  rw [← exp_add, neg_add_cancel, exp_zero] at he
  linarith only [he, hu]

omit [DecidableEq A] [DecidableEq B] in
/-- Independent Bernoulli marks give a sub-Gaussian sum for each fixed sign test. -/
theorem signedSum_subgaussian {p : ℝ} (I : A × B → Ω → Bool)
    (hm : ∀ e, Measurable (I e)) (hind : iIndepFun I P)
    (hp : ∀ e, (∫ ω, bit (I e ω) ∂P) = p) (u : Spins A B) :
    HasSubgaussianMGF (fun ω ↦ signedSum p (fun e ↦ I e ω) u)
      (Fintype.card A * (Fintype.card B : ℝ≥0)) P := by
  let Y (e : A × B) (b : Bool) := (bit b - p) * rankOne u e
  have hy (e : A × B) : HasSubgaussianMGF (Y e ∘ I e) 1 P := by
    let X (ω : Ω) := bit (I e ω) * rankOne u e
    have hmX : Measurable X :=
      ((measurable_of_finite bit).comp (hm e)).mul_const _
    have hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1) 1 := by
      refine ae_of_all _ fun ω ↦ ?_
      unfold X rankOne
      cases I e ω <;> cases u.1 e.1 <;> cases u.2 e.2 <;> norm_num [bit, Tilt.sign]
    have h := hasSubgaussianMGF_of_mem_Icc hmX.aemeasurable hb
    have he : (∫ ω, X ω ∂P) = p * rankOne u e := by
      unfold X
      rw [integral_mul_const, hp]
    have hc : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    rw [hc, he] at h
    exact h.congr (ae_of_all _ fun ω ↦ by simp [Y, X, sub_mul])
  have hi := hind.comp Y fun e ↦ measurable_of_finite _
  have h := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ)
    (c := fun _ ↦ 1) (fun e _ ↦ hy e)
  simpa [Fintype.card_prod, signedSum, Y] using h

variable (I : A × B → Ω → Bool) (hm : ∀ e, Measurable (I e))

include hm in
omit [DecidableEq A] [DecidableEq B] in
private theorem integrable_mask (f : (A × B → Bool) → ℝ) :
    Integrable (fun ω ↦ f (fun e ↦ I e ω)) P := by
  classical
  have h : Measurable (fun ω e ↦ I e ω) := Measurable.of_eval hm
  obtain ⟨C, hC⟩ := (Set.finite_range (fun b ↦ ‖f b‖)).bddAbove
  exact Integrable.of_bound ((measurable_of_finite f).comp h).aestronglyMeasurable C
    (ae_of_all P fun ω ↦ hC (Set.mem_range_self (f := fun b ↦ ‖f b‖) (fun e ↦ I e ω)))

include hm in
/-- Uniform mask error in expectation. The choice of replica pair can depend on all marks. -/
theorem integral_discrepancy_le [Nonempty A] [Nonempty B] {p : ℝ} (hind : iIndepFun I P)
    (hp : ∀ e, (∫ ω, bit (I e ω) ∂P) = p) :
    (∫ ω, discrepancy p (fun e ↦ I e ω) ∂P) ≤
      3 * √(1 / (Fintype.card A : ℝ) + 1 / (Fintype.card B : ℝ)) := by
  let X := fun u ω ↦ signedSum p (fun e ↦ I e ω) u
  let t := √(1 / (Fintype.card A : ℝ) + 1 / (Fintype.card B : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hcard : Fintype.card (Spins A B) = 2 ^ (Fintype.card A + Fintype.card B) := by
    simp [Spins, Fintype.card_prod, pow_add]
  have hb : (Fintype.card A * (Fintype.card B : ℝ)) * t ^ 2 =
      ((Fintype.card A + Fintype.card B : ℕ) : ℝ) := by
    unfold t
    rw [Real.sq_sqrt (by positivity), Nat.cast_add]
    have ha : 0 < (Fintype.card A : ℝ) := by positivity
    have hb : 0 < (Fintype.card B : ℝ) := by positivity
    field_simp
    ring
  have h := integral_max_abs_le X (signedSum_subgaussian I hm hind hp)
    (by positivity) hcard ht (by simpa using hb)
  unfold discrepancy
  rw [integral_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  refine h.trans_eq ?_
  rw [← hb]
  change _ = t * (3 * t * _)
  ring

variable (w : Ω → Weight (Spins A B))

include hm in
private theorem integrable_pair (hw : ∀ s, Measurable fun ω ↦ (w ω).prob s)
    (f : (A × B → Bool) → Spins A B → Spins A B → ℝ) :
    Integrable (fun ω ↦ ReplicaVariance.pairMean (w ω) (f (fun e ↦ I e ω))) P := by
  have bounded (s : Spins A B) : ∀ᵐ ω ∂P, ‖(w ω).prob s‖ ≤ 1 := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((w ω).prob_nonneg s)]
    exact (single_le_sum (fun y _ ↦ (w ω).prob_nonneg y) (mem_univ s)).trans_eq (w ω).sum_prob
  simp only [ReplicaVariance.pairMean, Weight.expect_prob, mul_sum]
  refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ ?_
  have h := integrable_mask (P := P) I hm (fun b ↦ f b s t)
  exact (h.bdd_mul (hw t).aestronglyMeasurable (bounded t)).bdd_mul
    (hw s).aestronglyMeasurable (bounded s)

/-- The fixed test gives a genuine disorder expectation for every measurable kernel. -/
theorem integrable_product_test (hw : ∀ s, Measurable fun ω ↦ (w ω).prob s) :
    Integrable (fun ω ↦ ReplicaVariance.pairMean (w ω)
      (fun s t ↦ max 0 (-productOverlap s t))) P :=
  integrable_pair (fun _ _ ↦ false) (fun _ ↦ measurable_const) w hw
    (fun _ s t ↦ max 0 (-productOverlap s t))

include hm in
/-- Crossing comparison. The replacement estimate is for the original observable,
so its error is outside the factor `1 / p`. The probability space of the replaced
system may also carry the Gaussians and the unreplaced disorder. -/
theorem crossing [Nonempty A] [Nonempty B] {p D err : ℝ} (hp : 0 < p)
    (hind : iIndepFun I P) (hmean : ∀ e, (∫ ω, bit (I e ω) ∂P) = p)
    (hw : ∀ s, Measurable fun ω ↦ (w ω).prob s)
    (hpos : (∫ ω, ReplicaVariance.pairMean (w ω)
      (fun s t ↦ max 0 (-covariance (fun e ↦ I e ω) s t)) ∂P) ≤ D)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (w' : Ω' → Weight (Spins A B))
    (hw' : ∀ s, Measurable fun ω ↦ (w' ω).prob s)
    (hrep : (∫ ω, ReplicaVariance.pairMean (w' ω)
      (fun s t ↦ max 0 (-productOverlap s t)) ∂P') ≤
      (∫ ω, ReplicaVariance.pairMean (w ω)
        (fun s t ↦ max 0 (-productOverlap s t)) ∂P) + err) :
    Integrable (fun ω ↦ ReplicaVariance.pairMean (w' ω)
      (fun s t ↦ max 0 (-productOverlap s t))) P' ∧
    (∫ ω, ReplicaVariance.pairMean (w' ω) (fun s t ↦ max 0 (-productOverlap s t)) ∂P') ≤
      (D + 3 * √(1 / (Fintype.card A : ℝ) + 1 / (Fintype.card B : ℝ))) / p + err := by
  refine ⟨integrable_product_test (P := P') w' hw', hrep.trans (add_le_add_left ?_ _)⟩
  rw [le_div_iff₀ hp, mul_comm, ← integral_const_mul]
  have hx := integrable_product_test (P := P) w hw
  have hy := integrable_pair (P := P) I hm w hw (fun b s t ↦ max 0 (-covariance b s t))
  have hd := integrable_mask (P := P) I hm (discrepancy p)
  refine (integral_mono (hx.const_mul p) (hy.add hd)
    (fun ω ↦ pairMean_le p (fun e ↦ I e ω) (w ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hy hd]
  exact add_le_add hpos (integral_discrepancy_le I hm hind hmean)

/-- The product law of the whole mask suffices, together with positivity and
replacement for bounded tests. The two disorder spaces can be different. -/
theorem crossing_of_product_law [Nonempty A] [Nonempty B] {p : Set.Icc (0 : ℝ) 1}
    {D err : ℝ} (hp : 0 < (p : ℝ)) (hmask : MeasurePreserving (fun ω e ↦ I e ω) P
      (Measure.pi fun _ ↦ bernoulliMeasure true false p))
    (hw : ∀ s, Measurable fun ω ↦ (w ω).prob s)
    (hpos : (∫ ω, ReplicaVariance.pairMean (w ω)
      (fun s t ↦ max 0 (-covariance (fun e ↦ I e ω) s t)) ∂P) ≤ D)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (w' : Ω' → Weight (Spins A B))
    (hw' : ∀ s, Measurable fun ω ↦ (w' ω).prob s)
    (hrep : ∀ f : Spins A B → Spins A B → ℝ, (∀ s t, |f s t| ≤ 1) →
      |(∫ ω, ReplicaVariance.pairMean (w' ω) f ∂P') -
        (∫ ω, ReplicaVariance.pairMean (w ω) f ∂P)| ≤ err) :
    Integrable (fun ω ↦ ReplicaVariance.pairMean (w' ω)
      (fun s t ↦ max 0 (-productOverlap s t))) P' ∧
    (∫ ω, ReplicaVariance.pairMean (w' ω) (fun s t ↦ max 0 (-productOverlap s t)) ∂P') ≤
      (D + 3 * √(1 / (Fintype.card A : ℝ) + 1 / (Fintype.card B : ℝ))) / p + err := by
  have he (e : A × B) : MeasurePreserving (I e) P (bernoulliMeasure true false p) :=
    (measurePreserving_eval (fun _ ↦ bernoulliMeasure true false p) e).comp hmask
  have hind : iIndepFun I P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun e ↦ (he e).measurable.aemeasurable)]
    simp only [hmask.map_eq, fun e ↦ (he e).map_eq]
  have hmean (e : A × B) : (∫ ω, bit (I e ω) ∂P) = (p : ℝ) := by
    rw [← integral_map (he e).measurable.aemeasurable
      (measurable_of_finite bit).aestronglyMeasurable, (he e).map_eq, integral_bernoulliMeasure]
    simp [bit]
  refine crossing I (fun e ↦ (he e).measurable) w hp hind hmean hw hpos P' w' hw' ?_
  have h := hrep _ product_test_bound
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

end Concentration

end StatMech.SpinGlass.PowerLaw.CrossMask
