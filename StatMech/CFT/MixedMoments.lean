module

public import StatMech.Potts.UnitPair
public import StatMech.Finite.Probability
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.Curry

/-!
# Mixed three-state moments from joint real probes

Given a tuple of complex observations, choose at each slot zero, its real part or its
imaginary part. The degree-`n` moments of these real sums determine every charged
product of length `n`. The sums must use a common sample across slots. In particular
the odd moments are needed, including degree three for the all-positive word.

For a random distribution the observations can be values on test functions. The
argument concerns moments and makes no assertion of point evaluation, moment
determinacy or reconstruction of a Hilbert space of fields.

`square_of_joint` applies the result to a common tuple of finite Potts test sums.
Weak convergence of this tuple and order-`2n` bounds on each individual sum are
inputs. The argument derives integrability and the limit for every charged product,
including the vanishing of nonneutral words. The inner volume limits are proved
without either input.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace StatMech.ThreeState.MixedMoments

variable {n : ℕ}

section Polarization

variable {A : Type*} [Fintype A] (w y : Fin n → A → ℂ)

/-- A missing index in a monomial leaves one full sum of weights as a factor. -/
private theorem missing_index (hw : ∀ i, ∑ a, w i a = 0)
    (p : Fin n → Fin n) (hp : ¬ Function.Bijective p) :
    ∑ d : Fin n → A, (∏ i, w i (d i)) * ∏ j, y (p j) (d (p j)) = 0 := by
  rw [← Finite.surjective_iff_bijective, Function.Surjective] at hp
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  have he : (univ.filter fun j ↦ p j = i) = ∅ := by
    exact filter_eq_empty_iff.mpr fun j _ ↦ hi j
  have hf (d : Fin n → A) :
      (∏ j, y (p j) (d (p j))) = ∏ k, ∏ _j ∈ univ.filter (fun j ↦ p j = k), y k (d k) :=
    (prod_fiberwise' univ p (fun k ↦ y k (d k))).symm
  simp_rw [hf, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k a ↦ w k a * ∏ _j ∈ univ.filter (fun j ↦ p j = k), y k a)]
  exact prod_eq_zero (mem_univ i) (by simp [he, hw])

/-- Weighted polarization. Expanding the power leaves exactly the `n!` permutations. -/
theorem polarize (hw : ∀ i, ∑ a, w i a = 0) :
    (∑ d : Fin n → A, (∏ i, w i (d i)) * (∑ i, y i (d i)) ^ n) =
      (n.factorial : ℂ) * ∏ i, ∑ a, w i a * y i a := by
  classical
  let term (p : Fin n → Fin n) :=
    ∑ d : Fin n → A, (∏ i, w i (d i)) * ∏ j, y (p j) (d (p j))
  have perm (e : Equiv.Perm (Fin n)) : term e = ∏ i, ∑ a, w i a * y i a := by
    rw [Fintype.prod_sum (fun i a ↦ w i a * y i a)]
    apply sum_congr rfl
    intro d _
    rw [Equiv.prod_comp e (fun i ↦ y i (d i)), prod_mul_distrib]
  simp_rw [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  calc
    ∑ p : Fin n → Fin n, term p = ∑ p : Fin n → Fin n with Function.Bijective p, term p := by
      refine (sum_subset (filter_subset _ _) fun p _ hp ↦ missing_index w y hw p ?_).symm
      simpa only [mem_filter_univ] using hp
    _ = ∑ e : Equiv.Perm (Fin n), term e := by
      exact sum_bij (fun p h ↦ Equiv.ofBijective p (mem_filter.mp h).2)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ by injection h)
        (fun e _ ↦ ⟨e, mem_filter.mpr ⟨mem_univ _, e.bijective⟩, Equiv.coe_fn_injective rfl⟩)
        (fun _ _ ↦ rfl)
    _ = _ := by simp [perm, Fintype.card_perm, nsmul_eq_mul]

end Polarization

/-- `true` is the charge +1, `false` its adjoint. -/
def word (s : Fin n → Bool) (z : Fin n → ℂ) : ℂ :=
  ∏ i, if s i then z i else conj (z i)

theorem word_adjoint (s : Fin n → Bool) (z : Fin n → ℂ) :
    word (fun i ↦ !s i) z = conj (word s z) := by
  rw [word, word, map_prod]
  exact prod_congr rfl fun i _ ↦ by cases s i <;> simp

/-- Slots marked `0` are omitted, `1` selects the real part and `2` the imaginary part. -/
def probe (d : Fin n → Fin 3) (z : Fin n → ℂ) : ℝ :=
  ∑ i, ![0, (z i).re, (z i).im] (d i)

theorem continuous_probe (d : Fin n → Fin 3) : Continuous (probe d) := by
  apply continuous_finsetSum
  intro i _
  generalize d i = a
  fin_cases a <;> simp <;> fun_prop

/-- The weights sum to zero and recover a value or its conjugate at degree one. -/
def weight (b : Bool) : Fin 3 → ℂ :=
  let u := if b then Complex.I else -Complex.I
  ![-1 - u, 1, u]

private theorem weight_sum (b : Bool) : ∑ a, weight b a = 0 := by
  simp [Fin.sum_univ_three, weight]
  ring

private theorem weight_eval (b : Bool) (z : ℂ) :
    (∑ a, weight b a * (![0, z.re, z.im] a : ℝ)) = if b then z else conj z := by
  cases b <;> apply Complex.ext <;> simp [Fin.sum_univ_three, weight]

/-- The coefficients are independent of the observations and of the law. -/
def reconstruct (s : Fin n → Bool) (P : (Fin n → Fin 3) → ℝ) : ℂ :=
  ∑ d, ((n.factorial : ℂ)⁻¹ * ∏ i, weight (s i) (d i)) * (P d : ℂ)

theorem word_eq (s : Fin n → Bool) (z : Fin n → ℂ) :
    word s z = reconstruct s (fun d ↦ probe d z ^ n) := by
  have h := polarize (fun i ↦ weight (s i))
    (fun i a ↦ ((![0, (z i).re, (z i).im] a : ℝ) : ℂ)) (fun i ↦ weight_sum (s i))
  simp_rw [weight_eval] at h
  unfold reconstruct probe
  simp only [Complex.ofReal_pow, Complex.ofReal_sum, mul_assoc, ← mul_sum]
  rw [h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rfl

/-- The same finite collection of real moment limits works for every sign vector. -/
theorem tendsto_reconstruct {ι : Type*} {l : Filter ι} {P : ι → (Fin n → Fin 3) → ℝ}
    {Q : (Fin n → Fin 3) → ℝ} (h : ∀ d, Tendsto (fun k ↦ P k d) l (𝓝 (Q d)))
    (s : Fin n → Bool) :
    Tendsto (fun k ↦ reconstruct s (P k)) l (𝓝 (reconstruct s Q)) :=
  tendsto_finsetSum univ fun d _ ↦
    (h d).ofReal.const_mul ((n.factorial : ℂ)⁻¹ * ∏ i, weight (s i) (d i))

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Fin n → ℂ}

/-- Absolute integrability of the same-degree real powers suffices. -/
def HasMoments (μ : Measure Ω) (Z : Ω → Fin n → ℂ) : Prop :=
  ∀ d, Integrable (fun ω ↦ probe d (Z ω) ^ n) μ

theorem HasMoments.integrable (h : HasMoments μ Z) (s : Fin n → Bool) :
    Integrable (fun ω ↦ word s (Z ω)) μ := by
  simp_rw [word_eq, reconstruct]
  exact integrable_finsetSum univ fun d _ ↦
    (h d).ofReal.const_mul ((n.factorial : ℂ)⁻¹ * ∏ i, weight (s i) (d i))

theorem integral_word (h : HasMoments μ Z) (s : Fin n → Bool) :
    (∫ ω, word s (Z ω) ∂μ) = reconstruct s (fun d ↦ ∫ ω, probe d (Z ω) ^ n ∂μ) := by
  simp_rw [word_eq, reconstruct]
  rw [integral_finsetSum univ]
  · simp only [integral_const_mul, integral_complex_ofReal]
  exact fun d _ ↦ (h d).ofReal.const_mul _

theorem integral_adjoint (μ : Measure Ω) (Z : Ω → Fin n → ℂ) (s : Fin n → Bool) :
    (∫ ω, word (fun i ↦ !s i) (Z ω) ∂μ) = conj (∫ ω, word s (Z ω) ∂μ) := by
  simp_rw [word_adjoint, integral_conj]

/-- The probability spaces may vary with the approximation. The hypotheses concern moments
of real linear combinations, including combinations using both components. -/
theorem tendsto_integral_word {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ k, MeasurableSpace (X k)] {ν : ∀ k, Measure (X k)} {Y : ∀ k, X k → Fin n → ℂ}
    (hY : ∀ k, HasMoments (ν k) (Y k)) (hZ : HasMoments μ Z)
    (h : ∀ d, Tendsto (fun k ↦ ∫ ω, probe d (Y k ω) ^ n ∂ν k) l
      (𝓝 (∫ ω, probe d (Z ω) ^ n ∂μ))) (s : Fin n → Bool) :
    Tendsto (fun k ↦ ∫ ω, word s (Y k ω) ∂ν k) l (𝓝 (∫ ω, word s (Z ω) ∂μ)) := by
  simp_rw [fun k ↦ integral_word (hY k) s, integral_word hZ s]
  exact tendsto_reconstruct h s

end Law

section FiniteLaw
variable {Ω J : Type*} [Fintype Ω] [Fintype J] (μ : Weight Ω)

private theorem expect_sum (g : J → Ω → ℂ) :
    μ.expect (fun ω ↦ ∑ j, g j ω) = ∑ j, μ.expect (g j) := by
  simp only [Weight.expect, Finset.smul_sum]
  rw [sum_comm]

private theorem expect_mul (c : ℂ) (g : Ω → ℂ) :
    μ.expect (fun ω ↦ c * g ω) = c * μ.expect g := by
  simp only [Weight.expect, Complex.real_smul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem expect_real (g : Ω → ℝ) :
    μ.expect (fun ω ↦ (g ω : ℂ)) = Complex.ofReal (μ.expect g) := by
  simp only [Weight.expect, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]

theorem expect_word (Z : Ω → Fin n → ℂ) (s : Fin n → Bool) :
    μ.expect (fun ω ↦ word s (Z ω)) =
      reconstruct s (fun d ↦ μ.expect (fun ω ↦ probe d (Z ω) ^ n)) := by
  simp_rw [word_eq, reconstruct, expect_sum, expect_mul, expect_real]

end FiniteLaw

section Truncation

private def clip (R t : ℝ) := max (-R) (min R t)

private theorem clip_bound {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clip R t| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_error {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |t - clip R t| ≤ R⁻¹ * t ^ 2 := by
  rw [le_inv_mul_iff₀ hR, clip]
  rcases le_total t (-R) with ht | ht
  · rw [min_eq_right (by linarith : t ≤ R), max_eq_left ht,
      abs_of_nonpos (sub_nonpos.mpr ht)]
    nlinarith [sq_nonneg (R + t)]
  rcases le_total t R with hu | hu
  · rw [min_eq_right hu, max_eq_right ht, sub_self, abs_zero, mul_zero]
    exact sq_nonneg _
  rw [min_eq_left hu, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg (sub_nonneg.mpr hu)]
  nlinarith [sq_nonneg (t - R)]

private theorem expect_clip_error {A : Type*} [Fintype A] (w : Weight A)
    {R : ℝ} (hR : 0 < R) (g : A → ℝ) :
    dist (w.expect g) (w.expect fun a ↦ clip R (g a)) ≤ R⁻¹ * w.expect (fun a ↦ g a ^ 2) := by
  simp only [Real.dist_eq, Weight.expect_prob, ← sum_sub_distrib, ← mul_sub, mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun a _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (w.prob_nonneg a), mul_left_comm R⁻¹]
  exact mul_le_mul_of_nonneg_left (clip_error hR _) (w.prob_nonneg a)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integral_clip {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto (fun R : ℕ ↦ ∫ ω, clip R (g ω) ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun ω ↦ |g ω|) _ hg.abs
  · intro R
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hR : (0 : ℝ) ≤ R := by positivity
    exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hR) (neg_abs_le _)),
      max_le ((neg_nonpos.mpr hR).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩
  · refine Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g ω|)] with R h
    rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  intro R
  exact (show Continuous (clip R) by unfold clip; fun_prop).comp_aestronglyMeasurable hg.1

variable {ι : Type*} {l : Filter ι} {A : ι → Type*} [∀ i, Fintype (A i)]
  {w : ∀ i, Weight (A i)} {Y : ∀ i, A i → ℝ} {Z : Ω → ℝ}

/-- Weak convergence of one scalar observable from finite laws. -/
def ScalarWeak (l : Filter ι) (w : ∀ i, Weight (A i)) (Y : ∀ i, A i → ℝ)
    (μ : Measure Ω) (Z : Ω → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ t, |g t| ≤ C) →
    Tendsto (fun i ↦ (w i).expect (fun a ↦ g (Y i a))) l (𝓝 (∫ ω, g (Z ω) ∂μ))

/-- A bound of order `2n` is required only eventually, and may depend on the probe. -/
def PowerBound (n : ℕ) (l : Filter ι) (w : ∀ i, Weight (A i)) (Y : ∀ i, A i → ℝ) : Prop :=
  ∃ C, ∀ᶠ i in l, (w i).expect (fun a ↦ (Y i a ^ n) ^ 2) ≤ C

private theorem probe_bound (hn : 0 < n) (d : Fin n → Fin 3) (z : Fin n → ℂ) :
    (probe d z ^ n) ^ 2 ≤ (n : ℝ) ^ (2 * n) * ∑ j, ‖z j‖ ^ (2 * n) := by
  obtain ⟨i, hi, hm⟩ := exists_max_image univ (fun i ↦ ‖z i‖) ⟨⟨0, hn⟩, mem_univ _⟩
  have hp : |probe d z| ≤ n * ‖z i‖ := by
    unfold probe
    apply (abs_sum_le_sum_abs ..).trans
    have h (j : Fin n) (a : Fin 3) : |![0, (z j).re, (z j).im] a| ≤ ‖z j‖ := by
      fin_cases a
      · simp
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    simpa using sum_le_card_nsmul univ _ ‖z i‖ (fun j hj ↦ (h j (d j)).trans (hm j hj))
  rw [← pow_mul, mul_comm n 2, ← pow_abs_two_mul]
  apply (pow_le_pow_left₀ (abs_nonneg _) hp _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j ↦ ‖z j‖ ^ (2 * n))
    (fun _ _ ↦ by positivity) hi) (by positivity)

/-- Moment bounds can be proved separately for the individual test functions. Only
the weak limits need to refer to their joint sampling. -/
theorem PowerBound.of_coordinates {U : ∀ i, A i → Fin n → ℂ}
    (h : ∀ j, ∃ C, ∀ᶠ i in l, (w i).expect (fun a ↦ ‖U i a j‖ ^ (2 * n)) ≤ C)
    (d : Fin n → Fin 3) : PowerBound n l w (fun i a ↦ probe d (U i a)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Eventually.of_forall fun i ↦ by simp⟩
  choose C hC using h
  refine ⟨(n : ℝ) ^ (2 * n) * ∑ j, C j, ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  apply ((w i).expect_mono (fun a ↦ probe_bound hn d (U i a))).trans
  have he (c : ℝ) (g : Fin n → A i → ℝ) :
      (w i).expect (fun a ↦ c * ∑ j, g j a) = c * ∑ j, (w i).expect (g j) := by
    simp only [Weight.expect_prob, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..
  rw [he]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hi j) (by positivity)

theorem integrable_power [l.NeBot] [IsFiniteMeasure μ] (hZ : Measurable Z)
    (hw : ScalarWeak l w Y μ Z) (hb : PowerBound n l w Y) :
    Integrable (fun ω ↦ Z ω ^ n) μ := by
  obtain ⟨C, hC⟩ := hb
  let g (r : ℕ) (t : ℝ) := min (r : ℝ) |t ^ n|
  have hc (r) : Continuous (g r) := by unfold g; fun_prop
  have hn (r t) : 0 ≤ g r t := le_min (Nat.cast_nonneg _) (abs_nonneg _)
  have hu (r t) : ‖g r t‖ ≤ (r : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn r t)]
    exact min_le_left _ _
  have hi (r) : Integrable (fun ω ↦ g r (Z ω)) μ :=
    (integrable_const (r : ℝ)).mono' ((hc r).measurable.comp hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hu r _)
  have hbound (r) : (∫ ω, g r (Z ω) ∂μ) ≤ 1 + C := by
    apply le_of_tendsto (hw (g r) (hc r) ⟨r, fun t ↦ by simpa using hu r t⟩)
    filter_upwards [hC] with i hi'
    refine ((w i).expect_mono (g := fun a ↦ 1 + (Y i a ^ n) ^ 2) ?_).trans ?_
    · intro a
      refine (min_le_right _ _).trans ?_
      nlinarith [sq_nonneg (|Y i a ^ n| - 1), sq_abs (Y i a ^ n)]
    rw [Weight.expect_add, Weight.expect_const]
    exact add_le_add_right hi' _
  refine ⟨(hZ.pow_const n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he (ω) : ENNReal.ofReal ‖Z ω ^ n‖ = ⨆ r, ENNReal.ofReal (g r (Z ω)) := by
    rw [Real.norm_eq_abs]
    obtain ⟨r, hr⟩ := exists_nat_ge |Z ω ^ n|
    refine le_antisymm (le_iSup_of_le r ?_) (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal
      (min_le_right _ _))
    simp only [g, min_eq_right hr, le_refl]
  simp_rw [he]
  rw [lintegral_iSup (f := fun r ω ↦ ENNReal.ofReal (g r (Z ω)))
    (fun r ↦ ((hc r).measurable.comp hZ).ennreal_ofReal)
    (fun _ _ h ω ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (by exact_mod_cast h)))]
  refine lt_of_le_of_lt (iSup_le fun r ↦ ?_) (ENNReal.ofReal_lt_top (r := 1 + C))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi r) (Eventually.of_forall fun ω ↦ hn r _)]
  exact ENNReal.ofReal_le_ofReal (hbound r)

/-- Weak convergence against bounded continuous tests, with a uniform second moment of
the power, upgrades to convergence of the power itself. The sample spaces can change. -/
theorem tendsto_power
    (hZ : Integrable (fun ω ↦ Z ω ^ n) μ)
    (hw : ScalarWeak l w Y μ Z) (hb : PowerBound n l w Y) :
    Tendsto (fun i ↦ (w i).expect (fun a ↦ Y i a ^ n)) l (𝓝 (∫ ω, Z ω ^ n ∂μ)) := by
  obtain ⟨C, hC⟩ := hb
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / 3 := by positivity
  have ht : Tendsto (fun R : ℕ ↦ (R : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  obtain ⟨R, hR, hsmall, htail⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (gt_mem_nhds hδ)).and
      (Metric.tendsto_nhds.mp (integral_clip hZ) _ hδ))).exists
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have ht' := hw (fun t ↦ clip R (t ^ n)) (by unfold clip; fun_prop)
    ⟨R, fun t ↦ clip_bound hR'.le _⟩
  filter_upwards [hC, Metric.tendsto_nhds.mp ht' _ hδ] with i hi hi'
  have herr := (expect_clip_error (w i) hR' (fun a ↦ Y i a ^ n)).trans_lt
    ((mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hR'.le)).trans_lt hsmall)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add herr
    ((dist_triangle _ _ _).trans_lt (add_lt_add hi' htail))).trans_eq (by ring))

end Truncation

section Lattice
open Classical
variable {J : Type*} [Fintype J] (M : SpinMesh)

/-- Each sample is drawn once for the whole tuple. -/
abbrev spinLaw := M.net.potts M.v M.nonneg (ZMod 3)

def atom (b : Bool) (z : ℂ) (σ : M.V → ZMod 3) : ℂ :=
  ↑M.scale * ZMod.stdAddChar (σ (M.site z) * clock b)

private theorem atom_conj (z : ℂ) (σ : M.V → ZMod 3) :
    conj (atom M true z σ) = atom M false z σ := by
  simp [atom, clock, AddChar.map_neg_eq_conj]

theorem expect_atoms (s : Fin n → Bool) (x : Fin n → ℂ) :
    (spinLaw M).expect (fun σ ↦ ∏ i, atom M (s i) (x i) σ) = M.moment n s x := by
  rw [SpinMesh.moment, ← Weight.expect_smul]
  apply congrArg (spinLaw M).expect
  funext σ
  simp only [atom, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_pow, spinWord, Function.comp_apply]

private def linearProduct (x : J → ℂ) (b : Fin n → J → Bool) (a : Fin n → J → ℂ)
    (σ : M.V → ZMod 3) : ℂ :=
  ∏ i, ∑ j, a i j * atom M (b i j) (x j) σ

private theorem expect_linear (x : J → ℂ) (b : Fin n → J → Bool) (a : Fin n → J → ℂ) :
    (spinLaw M).expect (linearProduct M x b a) =
      ∑ p : Fin n → J, (∏ i, a i (p i)) * M.moment n (fun i ↦ b i (p i)) (x ∘ p) := by
  unfold linearProduct
  simp_rw [Fintype.prod_sum, prod_mul_distrib, expect_sum, expect_mul]
  exact sum_congr rfl fun p _ ↦ congrArg _ (expect_atoms M (fun i ↦ b i (p i)) (x ∘ p))

/-- Finite test sums. Quadrature weights can be included in `f`. -/
def smear (x : J → ℂ) (f : Fin n → J → ℂ) (σ : M.V → ZMod 3) (i : Fin n) : ℂ :=
  ∑ j, f i j * atom M true (x j) σ

/-- The conjugate charge conjugates the test coefficient too. Repeated marks are retained. -/
def smearedMoment (F : Correlations) (x : J → ℂ) (f : Fin n → J → ℂ) (s : Fin n → Bool) : ℂ :=
  ∑ p : Fin n → J, word s (fun i ↦ f i (p i)) * F n s (x ∘ p)

theorem expect_smear (x : J → ℂ) (f : Fin n → J → ℂ) (s : Fin n → Bool) :
    (spinLaw M).expect (fun σ ↦ word s (smear M x f σ)) = smearedMoment M.moment x f s := by
  let b i (_ : J) := s i
  let a i j := if s i then f i j else conj (f i j)
  refine Eq.trans ?_ (expect_linear M x b a)
  apply congrArg (spinLaw M).expect
  funext σ
  apply prod_congr rfl
  intro i _
  cases h : s i <;> simp [a, b, smear, h, map_sum, atom_conj]

private def component (d : Fin 3) : ℂ := ![0, 1 / 2, -Complex.I / 2] d

private theorem component_eq (d : Fin 3) (z : ℂ) :
    ((![0, z.re, z.im] d : ℝ) : ℂ) = component d * z + conj (component d * z) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
    fin_cases d <;> simp [component] <;> ring
  simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel]

private def coeff (d : Fin n → Fin 3) (f : Fin n → J → ℂ) (p : Fin n × J × Bool) : ℂ :=
  let c := component (d p.1) * f p.1 p.2.1
  if p.2.2 then c else conj c

private theorem probe_smear (x : J → ℂ) (f : Fin n → J → ℂ) (d : Fin n → Fin 3)
    (σ : M.V → ZMod 3) :
    (probe d (smear M x f σ) : ℂ) = ∑ p : Fin n × J × Bool,
      coeff d f p * atom M p.2.2 (x p.2.1) σ := by
  simp only [probe, Complex.ofReal_sum, component_eq, smear, mul_sum, map_sum, map_mul,
    atom_conj, Fintype.sum_prod_type, Fintype.sum_bool, coeff, ite_true, Bool.false_eq_true,
    ite_false, sum_add_distrib, mul_assoc]

/-- The real probes are taken before any infinite-volume or mesh limit. -/
def probeMoment (x : J → ℂ) (f : Fin n → J → ℂ) (d : Fin n → Fin 3) : ℝ :=
  (spinLaw M).expect (fun σ ↦ probe d (smear M x f σ) ^ n)

theorem smearedMoment_eq (x : J → ℂ) (f : Fin n → J → ℂ) (s : Fin n → Bool) :
    smearedMoment M.moment x f s = reconstruct s (probeMoment M x f) :=
  (expect_smear M x f s).symm.trans (expect_word _ _ s)

private theorem probeMoment_eq (x : J → ℂ) (f : Fin n → J → ℂ) (d : Fin n → Fin 3) :
    (probeMoment M x f d : ℂ) = ∑ p : Fin n → Fin n × J × Bool,
      (∏ i, coeff d f (p i)) * M.moment n (fun i ↦ (p i).2.2) (fun i ↦ x (p i).2.1) := by
  let y := fun p : Fin n × J × Bool ↦ x p.2.1
  let b := fun (_ : Fin n) (p : Fin n × J × Bool) ↦ p.2.2
  refine Eq.trans ?_ (expect_linear M y b (fun _ ↦ coeff d f))
  rw [probeMoment, ← expect_real]
  apply congrArg (spinLaw M).expect
  funext σ
  rw [Complex.ofReal_pow, probe_smear]
  simp only [linearProduct, y, b, prod_const, card_univ, Fintype.card_fin]

end Lattice

section Volume
open Classical
variable {J : Type*} [Fintype J] {N : ℕ → SpinMesh}

/-- Real scalar data on a fixed mesh, obtained by free volume exhaustion. -/
def volumeProbe (N : ℕ → SpinMesh) (x : J → ℂ) (f : Fin n → J → ℂ)
    (d : Fin n → Fin 3) : ℝ :=
  limUnder atTop fun r ↦ probeMoment (N r) x f d

/-- A probe power uses repeated marks, covered by the fixed-mesh volume theorem. -/
theorem tendsto_probeMoment (hN : NestedSpinMeshes N) (x : J → ℂ) (f : Fin n → J → ℂ)
    (d : Fin n → Fin 3) :
    Tendsto (fun r ↦ probeMoment (N r) x f d) atTop (𝓝 (volumeProbe N x f d)) := by
  have hv : Tendsto (fun r ↦ (probeMoment (N r) x f d : ℂ)) atTop
      (𝓝 (∑ p : Fin n → Fin n × J × Bool, (∏ i, coeff d f (p i)) *
        volumeLimit N n (fun i ↦ (p i).2.2) (fun i ↦ x (p i).2.1))) := by
    simp_rw [probeMoment_eq]
    exact tendsto_finsetSum univ fun p _ ↦
      (hN.tendsto (fun i ↦ (p i).2.2) (fun i ↦ x (p i).2.1)).const_mul _
  apply tendsto_nhds_limUnder
  have hr := (Complex.continuous_re.tendsto _).comp hv
  simp only [Function.comp_def, Complex.ofReal_re] at hr
  exact ⟨_, hr⟩

theorem tendsto_smearedMoment (hN : NestedSpinMeshes N) (x : J → ℂ) (f : Fin n → J → ℂ)
    (s : Fin n → Bool) :
    Tendsto (fun r ↦ (spinLaw (N r)).expect (fun σ ↦ word s (smear (N r) x f σ)))
      atTop (𝓝 (smearedMoment (volumeLimit N) x f s)) := by
  simp_rw [expect_smear, smearedMoment]
  exact tendsto_finsetSum univ fun p _ ↦ (hN.tendsto s (x ∘ p)).const_mul _

/-- Order `2m` absolute moment of a single complex test, in terms of charged correlations. -/
def absoluteMoment (F : Correlations) (x : J → ℂ) (g : J → ℂ) (m : ℕ) : ℝ :=
  (smearedMoment F x (fun _ : Fin (m + m) ↦ g)
    (Fin.append (fun _ : Fin m ↦ true) (fun _ : Fin m ↦ false))).re

theorem tendsto_absoluteMoment (hN : NestedSpinMeshes N) (x : J → ℂ) (f : Fin n → J → ℂ)
    (i : Fin n) (m : ℕ) :
    Tendsto (fun r ↦ (spinLaw (N r)).expect (fun σ ↦ ‖smear (N r) x f σ i‖ ^ (2 * m)))
      atTop (𝓝 (absoluteMoment (volumeLimit N) x (f i) m)) := by
  let s := Fin.append (fun _ : Fin m ↦ true) (fun _ : Fin m ↦ false)
  let g := fun _ : Fin (m + m) ↦ f i
  have he (M : SpinMesh) (σ : M.V → ZMod 3) :
      word s (smear M x g σ) = ((‖smear M x f σ i‖ ^ (2 * m) : ℝ) : ℂ) := by
    rw [word, Fin.prod_univ_add]
    simp only [s, Fin.append_left, Fin.append_right, ite_true, Bool.false_eq_true, ite_false,
      g, smear, prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul, ← Complex.ofReal_pow]
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_smearedMoment hN x g s)
  simp only [Function.comp_def, he, expect_real, Complex.ofReal_re] at ht
  exact ht

/-- Reconstruction and volume exhaustion commute for every finitely supported tuple. -/
theorem volume_eq (hN : NestedSpinMeshes N) (x : J → ℂ) (f : Fin n → J → ℂ)
    (s : Fin n → Bool) :
    smearedMoment (volumeLimit N) x f s = reconstruct s (volumeProbe N x f) := by
  apply tendsto_nhds_unique (tendsto_smearedMoment hN x f s)
  simp_rw [expect_smear, smearedMoment_eq]
  exact tendsto_reconstruct (tendsto_probeMoment hN x f) s

theorem volume_selection (hN : NestedSpinMeshes N) (x : J → ℂ) (f : Fin n → J → ℂ)
    (s : Fin n → Bool) (hs : ∑ i, clock (s i) ≠ 0) :
    smearedMoment (volumeLimit N) x f s = 0 := by
  apply tendsto_nhds_unique (tendsto_smearedMoment hN x f s)
  simp only [expect_smear, smearedMoment, fun r y ↦ (N r).selection s y hs, mul_zero,
    sum_const_zero]
  exact tendsto_const_nhds

end Volume

section Square
open SquareBox Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Fin n → ℂ}
  {J : ℕ → Type*} [∀ k, Fintype (J k)] {x : ∀ k, J k → ℂ} {f : ∀ k, Fin n → J k → ℂ}

/-- At activity `√3` in unit-pair normalization, the real projection limits of finite
test sums suffice for all charged moments of the proposed limiting field. The support
and coefficients may depend on the mesh. Volume is taken first at each mesh. -/
theorem tendsto_square (hZ : HasMoments μ Z)
    (h : ∀ d, Tendsto (fun k ↦ volumeProbe (normalized k) (x k) (f k) d) atTop
      (𝓝 (∫ ω, probe d (Z ω) ^ n ∂μ))) (s : Fin n → Bool) :
    Tendsto (fun k ↦ smearedMoment (volumeLimit (normalized k)) (x k) (f k) s) atTop
      (𝓝 (∫ ω, word s (Z ω) ∂μ)) := by
  simp_rw [fun k ↦ volume_eq (nested unitScale unitScale_pos k) (x k) (f k) s, integral_word hZ s]
  exact tendsto_reconstruct h s

theorem square_selection (hZ : HasMoments μ Z)
    (h : ∀ d, Tendsto (fun k ↦ volumeProbe (normalized k) (x k) (f k) d) atTop
      (𝓝 (∫ ω, probe d (Z ω) ^ n ∂μ))) (s : Fin n → Bool) (hs : ∑ i, clock (s i) ≠ 0) :
    (∫ ω, word s (Z ω) ∂μ) = 0 := by
  apply tendsto_nhds_unique (tendsto_square hZ h s)
  simp_rw [fun k ↦ volume_selection (nested unitScale unitScale_pos k) (x k) (f k) s hs]
  exact tendsto_const_nhds

/-- The first index is mesh refinement, the second volume. For each sufficiently fine
mesh the threshold volume may depend on that mesh. -/
abbrev volumeFirst : Filter (ℕ × ℕ) := atTop.curry atTop

private theorem volumeFirst_neBot : volumeFirst.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have he := mem_curry_iff.mp (empty_mem_iff_bot.mpr h)
  exact he.exists.choose_spec.exists.choose_spec

abbrev boxLaw (p : ℕ × ℕ) := spinLaw (normalized p.1 p.2)

def boxProbe (x : ∀ k, J k → ℂ) (f : ∀ k, Fin n → J k → ℂ) (d : Fin n → Fin 3)
    (p : ℕ × ℕ) (σ : (normalized p.1 p.2).V → ZMod 3) : ℝ :=
  probe d (smear (normalized p.1 p.2) (x p.1) (f p.1) σ)

/-- The marginal estimates in `square_of_joint` may be supplied after volume exhaustion. -/
theorem box_bound_of_volume (hb : ∀ i, ∃ C, ∀ᶠ k in atTop,
    absoluteMoment (volumeLimit (normalized k)) (x k) (f k i) n ≤ C) :
    ∀ i, ∃ C, ∀ᶠ p in volumeFirst, (boxLaw p).expect (fun σ ↦
      ‖smear (normalized p.1 p.2) (x p.1) (f p.1) σ i‖ ^ (2 * n)) ≤ C := by
  intro i
  obtain ⟨C, hC⟩ := hb i
  refine ⟨C + 1, eventually_curry_iff.mpr ?_⟩
  filter_upwards [hC] with k hk
  have ht := tendsto_absoluteMoment (nested unitScale unitScale_pos k) (x k) (f k) i n
  exact ht.eventually (ge_mem_nhds (hk.trans_lt (by linarith : C < C + 1)))

/-- Weak scalar tests plus the eventual `2n` bound imply absolute integrability, convergence
of every charged word and the charge selection rule. The tests use the same candidate law
for every probe. No mixed moment convergence is assumed. -/
theorem square_of_weak [IsProbabilityMeasure μ]
    (hZ : ∀ d, Measurable (fun ω ↦ probe d (Z ω)))
    (hw : ∀ d, ScalarWeak volumeFirst boxLaw (boxProbe x f d) μ (fun ω ↦ probe d (Z ω)))
    (hb : ∀ d, PowerBound n volumeFirst boxLaw (boxProbe x f d)) (s : Fin n → Bool) :
    Integrable (fun ω ↦ word s (Z ω)) μ ∧
    Tendsto (fun k ↦ smearedMoment (volumeLimit (normalized k)) (x k) (f k) s) atTop
      (𝓝 (∫ ω, word s (Z ω) ∂μ)) ∧
    (∑ i, clock (s i) ≠ 0 → (∫ ω, word s (Z ω) ∂μ) = 0) := by
  have : volumeFirst.NeBot := volumeFirst_neBot
  have hi : HasMoments μ Z := fun d ↦ integrable_power (hZ d) (hw d) (hb d)
  have ht (d) : Tendsto (fun k ↦ volumeProbe (normalized k) (x k) (f k) d) atTop
      (𝓝 (∫ ω, probe d (Z ω) ^ n ∂μ)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hfull := tendsto_power (hi d) (hw d) (hb d)
    have he := eventually_curry_iff.mp (Metric.tendsto_nhds.mp hfull _ (half_pos hε))
    filter_upwards [he] with k hk
    have hv := tendsto_probeMoment (nested unitScale unitScale_pos k) (x k) (f k) d
    exact lt_of_le_of_lt (le_of_tendsto (hv.dist tendsto_const_nhds)
      (hk.mono fun _ h ↦ h.le)) (half_lt_self hε)
  exact ⟨hi.integrable s, tendsto_square hi ht s, square_selection hi ht s⟩

/-- A joint distributional limit on a finite tuple and marginal bounds of order `2n`
suffice. The inner limit of each lattice moment is `tendsto_smearedMoment`. -/
theorem square_of_joint [IsProbabilityMeasure μ] (hZ : Measurable Z)
    (hw : ∀ g : (Fin n → ℂ) → ℝ, Continuous g → (∃ C, ∀ z, |g z| ≤ C) →
      Tendsto (fun p : ℕ × ℕ ↦ (boxLaw p).expect (fun σ ↦
        g (smear (normalized p.1 p.2) (x p.1) (f p.1) σ))) volumeFirst
          (𝓝 (∫ ω, g (Z ω) ∂μ)))
    (hb : ∀ i, ∃ C, ∀ᶠ p in volumeFirst, (boxLaw p).expect (fun σ ↦
      ‖smear (normalized p.1 p.2) (x p.1) (f p.1) σ i‖ ^ (2 * n)) ≤ C)
    (s : Fin n → Bool) :
    Integrable (fun ω ↦ word s (Z ω)) μ ∧
    Tendsto (fun k ↦ smearedMoment (volumeLimit (normalized k)) (x k) (f k) s) atTop
      (𝓝 (∫ ω, word s (Z ω) ∂μ)) ∧
    (∑ i, clock (s i) ≠ 0 → (∫ ω, word s (Z ω) ∂μ) = 0) := by
  refine square_of_weak (x := x) (f := f) (fun d ↦ (continuous_probe d).measurable.comp hZ)
    ?_ ?_ s
  · rintro d g hg ⟨C, hC⟩
    exact hw (g ∘ probe d) (hg.comp (continuous_probe d)) ⟨C, fun z ↦ hC (probe d z)⟩
  intro d
  unfold boxProbe
  exact PowerBound.of_coordinates (n := n) (l := volumeFirst) (w := boxLaw)
    (U := fun p ↦ smear (normalized p.1 p.2) (x p.1) (f p.1)) hb d

end Square

section PointTests
open SquareBox Classical

/-- Point probes at fixed mesh only. -/
def pointProbes (k : ℕ) (x : Fin n → ℂ) : (Fin n → Fin 3) → ℝ :=
  volumeProbe (normalized k) x (fun i j ↦ if j = i then 1 else 0)

theorem reconstruct_points (k : ℕ) (s : Fin n → Bool) (x : Fin n → ℂ) :
    reconstruct s (pointProbes k x) = volumeLimit (normalized k) n s x := by
  let f : Fin n → Fin n → ℂ := fun i j ↦ if j = i then 1 else 0
  have he (M : SpinMesh) :
      (spinLaw M).expect (fun σ ↦ word s (smear M x f σ)) = M.moment n s x := by
    rw [← expect_atoms]
    apply congrArg (spinLaw M).expect
    funext σ
    apply prod_congr rfl
    intro i _
    cases h : s i <;> simp [smear, f, atom_conj]
  have hN := nested unitScale unitScale_pos k
  rw [pointProbes, ← volume_eq hN]
  apply tendsto_nhds_unique (tendsto_smearedMoment hN x f s)
  simp_rw [he]
  exact hN.tendsto s x

theorem reconstruct_pair (k : ℕ) :
    reconstruct ![true, false] (pointProbes k ![0, 1]) = 1 :=
  (reconstruct_points k _ _).trans (normalized_unit k)

/-- Odd powers retain the strictly positive all-plus triple on every fixed mesh.
This bound does not give a strictly positive continuum limit. -/
theorem reconstruct_triple (k : ℕ) (x : Fin 3 → ℂ) :
    0 < (reconstruct ![true, true, true] (pointProbes k x)).re := by
  rw [reconstruct_points]
  apply (volume_pos_iff unitScale unitScale_pos k _ _).mpr
  rw [Fin.sum_univ_three]
  decide

end PointTests

end StatMech.ThreeState.MixedMoments
