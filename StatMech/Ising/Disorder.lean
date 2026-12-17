module

public import StatMech.Ising.Interpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Fixed-volume disorder averaging on the finite set of replaced edges. -/
@[expose] public section
noncomputable section
open Finset Real MeasureTheory Filter Topology
namespace StatMech.Interpolation

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
  (O : Ω → ℝ) (β : ℝ) (B : E → Ω → Bool) (A : Ω → ℝ)

/-- Squared quenched correlation conditional on the unchanged exterior score A. -/
def corr (J : E → ℝ) : ℝ := (law β J B A).expect O ^ 2

def marked (σ : Ω) : ℝ := O σ * ∏ e, bonds B e σ

omit [DecidableEq E] in
theorem corr_measurable : Measurable (corr O β B A) := by
  unfold corr Weight.expect Weight.total law Weight.gibbs
  simp only [smul_eq_mul]
  fun_prop

omit [DecidableEq E] in
theorem corr_le_one (hO : ∀ σ, |O σ| ≤ 1) (J : E → ℝ) :
    corr O β B A J ≤ 1 := by
  let μ := law β J B A
  have hu : |∑ σ, μ.mass σ * O σ| ≤ μ.total := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (μ.nonneg σ)]
    exact mul_le_of_le_one_right (μ.nonneg σ) (hO σ)
  have he : |μ.expect O| ≤ 1 := by
    simp only [Weight.expect, smul_eq_mul, abs_mul, abs_inv, abs_of_pos μ.total_pos]
    exact (inv_mul_le_iff₀ μ.total_pos).mpr (by simpa using hu)
  change μ.expect O ^ 2 ≤ 1
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2

omit [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem marked_bound (hO : ∀ σ, |O σ| ≤ 1) (σ : Ω) : |marked O B σ| ≤ 1 := by
  have hb (e : E) : |bonds B e σ| = 1 := by
    unfold bonds
    cases B e σ <;> simp [Tilt.sign]
  simpa only [marked, abs_mul, abs_prod, hb, prod_const_one, mul_one] using hO σ

variable (μ : Measure (E → ℝ)) [IsProbabilityMeasure μ]

omit [DecidableEq E] in
theorem corr_integrable (hO : ∀ σ, |O σ| ≤ 1) : Integrable (corr O β B A) μ := by
  refine Integrable.of_bound (corr_measurable O β B A).aestronglyMeasurable 1
    (Eventually.of_forall fun J ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ corr O β B A J from sq_nonneg _)]
  exact corr_le_one O β B A hO J

private theorem sum_switch_abs (f : (E → ℝ) → ℝ) (J : E → ℝ) :
    ∑ s, f (switched (fun e ↦ |J e|) s) = ∑ s, f (switched J s) := by
  let flip (s : E → Bool) (e : E) := s e ^^ decide (J e < 0)
  have hi : Function.Involutive flip := by
    intro s
    ext e
    simp [flip]
  have he (s : E → Bool) : switched (fun e ↦ |J e|) s = switched J (flip s) := by
    ext e
    unfold switched flip
    rw [Tilt.sign_xor, mul_assoc]
    by_cases h : J e < 0
    · simp [h, abs_of_neg h, Tilt.sign]
    simp [h, abs_of_nonneg (le_of_not_gt h), Tilt.sign]
  simp_rw [he]
  exact Equiv.sum_comp hi.toPerm (fun s ↦ f (switched J s))

/-- The replacement window and the original-disorder tail event are separate restrictions. -/
def window (a d : ℝ) : Set (E → ℝ) := {J | ∀ e, |J e| ∈ Set.Icc a d}

def bad (M : ℝ) : Set (E → ℝ) := ⋃ e, {J | M < |J e|}

omit [DecidableEq E] in
private theorem bad_measurable (M : ℝ) : MeasurableSet (bad (E := E) M) := by
  unfold bad
  refine MeasurableSet.iUnion fun e ↦ measurableSet_lt measurable_const ?_
  fun_prop

omit [DecidableEq E] [IsProbabilityMeasure μ] in
theorem union_tail {M tail : ℝ} (ht : ∀ e, μ.real {J | M < |J e|} ≤ tail) :
    μ.real (bad M) ≤ Fintype.card E * tail := by
  refine (measureReal_iUnion_fintype_le (μ := μ) (fun e ↦ {J | M < |J e|})).trans ?_
  simpa using sum_le_sum (s := univ) (fun e _ ↦ ht e)

omit [Fintype E] [DecidableEq E] [IsProbabilityMeasure μ] in
private theorem switch_integral (f : (E → ℝ) → ℝ) (hf : Integrable f μ)
    (hflip : ∀ s, MeasurePreserving (fun J ↦ switched J s) μ μ) (s : E → Bool) :
    ∫ J, f (switched J s) ∂μ = ∫ J, f J ∂μ := by
  have hp := hflip s
  rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable),
    hp.map_eq]

omit [DecidableEq E] in
private theorem window_measurable (a d : ℝ) : MeasurableSet (window (E := E) a d) := by
  simp only [window, Set.ofPred_forall]
  refine MeasurableSet.iInter fun e ↦ ?_
  exact (show Measurable (fun J : E → ℝ ↦ |J e|) by fun_prop) measurableSet_Icc

/-- A pointwise bound valid throughout the replacement window costs at most the inverse
window probability. The replacements are averaged by sign symmetry of the original law. -/
theorem average_window {a d C z : ℝ} (hC : 0 ≤ C)
    (f : (E → ℝ) → ℝ) (hf : Integrable f μ) (hf0 : ∀ J, 0 ≤ f J)
    (hflip : ∀ s, MeasurePreserving (fun J ↦ switched J s) μ μ)
    (h : ∀ W, (∀ e, W e ∈ Set.Icc a d) → z ≤ C * ∑ s, f (switched W s)) :
    μ.real (window a d) * z ≤ C * (2 ^ Fintype.card E * ∫ J, f J ∂μ) := by
  let g (s : E → Bool) (J : E → ℝ) := f (switched J s)
  have hi (s : E → Bool) (_ : s ∈ univ) : Integrable (g s) μ :=
    (hflip s).integrable_comp_of_integrable hf
  have hw := window_measurable (E := E) a d
  have hh : (window a d).indicator (fun _ ↦ z) ≤ fun J ↦ C * ∑ s, g s J := by
    intro J
    by_cases hJ : J ∈ window a d
    · rw [Set.indicator_of_mem hJ]
      simpa only [sum_switch_abs, g] using h (fun e ↦ |J e|) hJ
    rw [Set.indicator_of_notMem hJ]
    exact mul_nonneg hC (sum_nonneg fun _ _ ↦ hf0 _)
  have ht := integral_mono ((integrable_const z).indicator hw)
    ((integrable_finsetSum univ hi).const_mul C) hh
  rw [integral_indicator hw, setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum univ hi] at ht
  simpa only [g, switch_integral μ f hf hflip, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using ht

omit [DecidableEq E] in
private theorem integrate_bad {M C tail : ℝ} (hC : 0 ≤ C)
    (ht : ∀ e, μ.real {J | M < |J e|} ≤ tail)
    (f : (E → ℝ) → ℝ) (hf : Integrable f μ) (hf1 : ∀ J, f J ≤ 1)
    (h : ∀ J, (∀ e, |J e| ≤ M) → f J ≤ C) :
    ∫ J, f J ∂μ ≤ C + Fintype.card E * tail := by
  have hm := bad_measurable (E := E) M
  have hh : f ≤ fun J ↦ C + (bad M).indicator (1 : (E → ℝ) → ℝ) J := by
    intro J
    dsimp only
    by_cases hJ : J ∈ bad M
    · rw [Set.indicator_of_mem hJ]
      exact (hf1 J).trans (le_add_of_nonneg_left hC)
    rw [Set.indicator_of_notMem hJ, add_zero]
    exact h J fun e ↦ le_of_not_gt fun he ↦ hJ (Set.mem_iUnion.mpr ⟨e, he⟩)
  have hi : Integrable ((bad M).indicator (1 : (E → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  have ha := integral_mono hf ((integrable_const C).add hi) hh
  simp only [Pi.add_apply, integral_add (integrable_const C) hi, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul] at ha
  exact ha.trans (add_le_add_right (union_tail μ ht) _)

private theorem cost_identity (δ p : ℝ) (m : ℕ) (z : ℝ) :
    8 ^ m / (δ ^ m) ^ 2 * (2 ^ m * z) / p ^ m = (16 / (p * δ ^ 2)) ^ m * z := by
  rw [show (16 : ℝ) = 8 * 2 by norm_num, div_pow, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m 2]
  ring

/-- Equation (8), conditional on any exterior score A. The joint law on the selected
edges need only have sign symmetry, a window mass lower bound and marginal tail bounds. -/
theorem disorder_sq {a d M p tail : ℝ} (hβ : 0 < β) (ha : 0 < a) (hp : 0 < p)
    (hO : ∀ σ, |O σ| ≤ 1)
    (hflip : ∀ s, MeasurePreserving (fun J ↦ switched J s) μ μ)
    (hw : p ^ Fintype.card E ≤ μ.real (window a d))
    (ht : ∀ e, μ.real {J | M < |J e|} ≤ tail) :
    (∫ J, corr (marked O B) β B A J ∂μ) ≤
      (16 / (p * separation β a d M ^ 2)) ^ Fintype.card E * (∫ J, corr O β B A J ∂μ) +
      Fintype.card E * tail := by
  have hi := corr_integrable O β B A μ hO
  have h0 (J : E → ℝ) : 0 ≤ corr O β B A J := sq_nonneg _
  have hn : 0 ≤ ∫ J, corr O β B A J ∂μ := integral_nonneg h0
  refine integrate_bad μ (by positivity) ht _ (corr_integrable _ β B A μ (marked_bound O B hO))
    (corr_le_one _ β B A (marked_bound O B hO)) ?_
  intro J hJ
  have hh := average_window μ (a := a) (d := d)
    (C := 8 ^ Fintype.card E / (separation β a d M ^ Fintype.card E) ^ 2)
    (z := corr (marked O B) β B A J) (by positivity) _ hi h0 hflip
    (fun W hW ↦ gibbs_sq O β J W B A hβ ha hW hJ)
  rw [← cost_identity, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans hh

/-- Pass a fixed displacement comparison along a common local subsequence. -/
theorem selected_comparison {odd site C tail : ℝ} {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 odd)) (hg : Tendsto g atTop (𝓝 site))
    (h : ∀ᶠ n in atTop, f n ≤ C * g n + tail) :
    odd ≤ C * site + tail :=
  le_of_tendsto_of_tendsto hf ((tendsto_const_nhds.mul hg).add tendsto_const_nhds) h

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def windowMass (a d : ℝ) : ℝ := ν.real {x | |x| ∈ Set.Icc a d}

def tailMass (M : ℝ) : ℝ := ν.real {x | M < |x|}

omit [DecidableEq E] in
theorem iid_switch (hs : MeasurePreserving (fun x ↦ -x) ν ν) (s : E → Bool) :
    MeasurePreserving (fun J ↦ switched J s) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
  apply measurePreserving_pi (fun _ : E ↦ ν) (fun _ ↦ ν)
    (f := fun e x ↦ Tilt.sign (s e) * x)
  intro e
  cases s e
  · simp only [Tilt.sign, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact MeasurePreserving.id ν
  simpa [Tilt.sign] using hs

omit [DecidableEq E] in
theorem iid_window (a d : ℝ) :
    (Measure.pi fun _ : E ↦ ν).real (window a d) = windowMass ν a d ^ Fintype.card E := by
  have hw : window (E := E) a d = Set.univ.pi (fun _ ↦ {x : ℝ | |x| ∈ Set.Icc a d}) := by
    ext J
    simp [window, Set.mem_pi]
  rw [hw, measureReal_def, Measure.pi_pi, prod_const, card_univ, ENNReal.toReal_pow]
  rfl

theorem tail_tendsto : Tendsto (fun n : ℕ ↦ tailMass ν n) atTop (𝓝 0) := by
  let S (n : ℕ) := {x : ℝ | (n : ℝ) < |x|}
  have hm : Antitone S := by
    intro n m h x hx
    exact lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast h) (show (m : ℝ) < |x| from hx)
  have hi : (⋂ n, S n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact hn.not_gt (Set.mem_iInter.mp hx n)
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := S)
    (fun n ↦ (show MeasurableSet (S n) by unfold S; measurability).nullMeasurableSet)
    hm ⟨0, measure_ne_top _ _⟩
  rw [hi, measure_empty] at h
  simpa only [tailMass, S, measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Independent symmetric couplings, including laws with a zero atom. -/
theorem iid_sq {a d M : ℝ} (hβ : 0 < β) (ha : 0 < a) (hp : 0 < windowMass ν a d)
    (hO : ∀ σ, |O σ| ≤ 1) (hs : MeasurePreserving (fun x ↦ -x) ν ν) :
    (∫ J, corr (marked O B) β B A J ∂(Measure.pi fun _ ↦ ν)) ≤
      (16 / (windowMass ν a d * separation β a d M ^ 2)) ^ Fintype.card E *
        (∫ J, corr O β B A J ∂(Measure.pi fun _ ↦ ν)) + Fintype.card E * tailMass ν M := by
  refine disorder_sq O β B A _ hβ ha hp hO (iid_switch ν hs) (iid_window ν a d).ge ?_
  intro e
  have hm : MeasurableSet {x : ℝ | M < |x|} := by measurability
  exact ((measurePreserving_eval (fun _ : E ↦ ν) e).measureReal_preimage hm.nullMeasurableSet).le

/-- The law has a positive bounded window away from zero as soon as it is nontrivial. -/
theorem exists_window (h : ν {x | x ≠ 0} ≠ 0) :
    ∃ a d, 0 < a ∧ 0 < windowMass ν a d := by
  by_contra! hn
  let S (n : ℕ) := {x : ℝ | |x| ∈ Set.Icc (1 / (n + 1 : ℝ)) (n : ℝ)}
  have hzero (n : ℕ) : ν (S n) = 0 := by
    have hz := hn (1 / (n + 1 : ℝ)) n (by positivity)
    exact (ENNReal.toReal_eq_zero_iff (ν (S n))).mp
      (le_antisymm hz ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top _ _)
  refine h (measure_mono_null ?_ (measure_iUnion_null hzero))
  intro x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr (show x ≠ 0 from hx))
  obtain ⟨n, hnx⟩ := exists_nat_gt |x|
  refine Set.mem_iUnion.mpr ⟨max m n, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (le_max_left m n)) _)) hm.le
  exact hnx.le.trans (Nat.cast_le.mpr (le_max_right m n))

variable {D : Type*} [MeasurableSpace D] (ξ : Measure D) [IsProbabilityMeasure ξ]
  (outside : D → Ω → ℝ)

def averaged : ℝ :=
  ∫ y, ∫ J, corr O β B (outside y) J ∂(Measure.pi fun _ ↦ ν) ∂ξ

omit [DecidableEq E] in
private theorem exterior_integrable (hO : ∀ σ, |O σ| ≤ 1)
    (he : ∀ σ, Measurable (fun y ↦ outside y σ)) :
    Integrable (fun y ↦ ∫ J, corr O β B (outside y) J ∂(Measure.pi fun _ ↦ ν)) ξ := by
  let f (p : D × (E → ℝ)) := corr O β B (outside p.1) p.2
  have hm : Measurable f := by
    unfold f corr Weight.expect Weight.total law Weight.gibbs
    simp only [smul_eq_mul]
    fun_prop
  have hi : Integrable f (ξ.prod (Measure.pi fun _ ↦ ν)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f p from sq_nonneg _)]
    exact corr_le_one O β B (outside p.1) hO p.2
  exact hi.integral_prod_left

/-- Comparison constant uniform in edge sets with at most N elements. For two
translated paths of length k one can take N = 2k even if the paths overlap. -/
def comparisonCost (a d M : ℝ) (N : ℕ) : ℝ :=
  max 1 (16 / (windowMass ν a d * separation β a d M ^ 2)) ^ N

/-- Averaging over an independent random exterior score preserves the uniform comparison.
The score may encode all unchanged couplings and any disorder-independent boundary rule. -/
theorem averaged_sq {a d M : ℝ} {N : ℕ} (hβ : 0 < β) (ha : 0 < a)
    (hp : 0 < windowMass ν a d) (hO : ∀ σ, |O σ| ≤ 1)
    (hs : MeasurePreserving (fun x ↦ -x) ν ν)
    (he : ∀ σ, Measurable (fun y ↦ outside y σ)) (hc : Fintype.card E ≤ N) :
    averaged (marked O B) β B ν ξ outside ≤
      comparisonCost β ν a d M N * averaged O β B ν ξ outside + N * tailMass ν M := by
  let C := comparisonCost β ν a d M N
  let t := (N : ℝ) * tailMass ν M
  have hi := exterior_integrable O β B ν ξ outside hO he
  have hj := exterior_integrable _ β B ν ξ outside (marked_bound O B hO) he
  have ht : (Fintype.card E : ℝ) * tailMass ν M ≤ t :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) measureReal_nonneg
  have hcost : (16 / (windowMass ν a d * separation β a d M ^ 2)) ^ Fintype.card E ≤ C :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hc)
  have h := integral_mono hj ((hi.const_mul C).add (integrable_const t)) fun y ↦
    (iid_sq O β B (outside y) ν hβ ha hp hO hs).trans <|
      add_le_add (mul_le_mul_of_nonneg_right hcost
        (integral_nonneg fun _ ↦ sq_nonneg _)) ht
  simp only [Pi.add_apply, integral_add (hi.const_mul C) (integrable_const t), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  exact h

/-- A pair of correlations realized on the same finite system, with at most N changed
edges. This records the finite graph data, with no comparison assumed. -/
inductive FinitePair (β : ℝ) (ν : Measure ℝ) (N : ℕ) : ℝ → ℝ → Prop where
  | mk {E Ω D : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
      [MeasurableSpace D] (O : Ω → ℝ) (B : E → Ω → Bool)
      (ξ : Measure D) [IsProbabilityMeasure ξ] (outside : D → Ω → ℝ)
      (hO : ∀ σ, |O σ| ≤ 1) (he : ∀ σ, Measurable (fun y ↦ outside y σ))
      (hc : Fintype.card E ≤ N) :
      FinitePair β ν N (averaged (marked O B) β B ν ξ outside) (averaged O β B ν ξ outside)

/-- Comparison for any displacement after taking local limits. The common subsequence
may depend on the displacement, while the bound on the number of edges is uniform. -/
theorem selected_iid {V : Type*} (odd site : V → ℝ) {N : ℕ} (hβ : 0 < β)
    (hs : MeasurePreserving (fun x ↦ -x) ν ν) (hn : ν {x | x ≠ 0} ≠ 0)
    (hl : ∀ x, ∃ f g : ℕ → ℝ, Tendsto f atTop (𝓝 (odd x)) ∧
      Tendsto g atTop (𝓝 (site x)) ∧ ∀ᶠ n in atTop, FinitePair β ν N (f n) (g n)) :
    ∃ C tail : ℕ → ℝ, Tendsto tail atTop (𝓝 0) ∧
      ∀ M x, odd x ≤ C M * site x + tail M := by
  obtain ⟨a, d, ha, hp⟩ := exists_window ν hn
  refine ⟨fun M ↦ comparisonCost β ν a d M N, fun M ↦ N * tailMass ν M, ?_, ?_⟩
  · simpa only [mul_zero] using (tail_tendsto ν).const_mul (N : ℝ)
  intro M x
  obtain ⟨f, g, hf, hg, hfg⟩ := hl x
  refine selected_comparison hf hg ?_
  filter_upwards [hfg] with n h
  generalize f n = c, g n = q at h ⊢
  cases h with
  | mk O B ξ outside hO he hc =>
    exact averaged_sq O β B ν ξ outside hβ ha hp hO hs he hc

end StatMech.Interpolation
