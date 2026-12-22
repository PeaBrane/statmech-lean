module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Near-optimal scores under independent binary perturbations

The induction uses nonnegative weights, with zero for absent configurations. Splitting off
one coordinate, the larger weight at each prefix is again a perturbed weight on the smaller
cube. The sum of the smaller weights is bounded by the entire globally losing sign. The two
terms use opposite orders of integration.
-/
@[expose] public section
noncomputable section
open Finset MeasureTheory Real
namespace StatMech.PerturbedPartition

variable {α : Type*} [Fintype α] [Nonempty α]

private def peak (f : α → ℝ) : ℝ := univ.sup' univ_nonempty f

private def mass (f : α → ℝ) : ℝ := (∑ x, f x) / peak f

private theorem le_peak (f : α → ℝ) (x : α) : f x ≤ peak f :=
  le_sup' f (mem_univ x)

private theorem peak_nn {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ peak f :=
  (hf (Classical.arbitrary α)).trans (le_peak f _)

private theorem mass_nn {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ mass f :=
  div_nonneg (sum_nonneg fun i _ ↦ hf i) (peak_nn hf)

private theorem mass_le {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : mass f ≤ Fintype.card α := by
  rw [mass, sum_div]
  simpa using sum_le_sum (s := univ) fun x _ ↦ div_le_one_of_le₀ (le_peak f x) (peak_nn hf)

private theorem peak_mul_mass {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    peak f * mass f = ∑ x, f x := by
  by_cases h : peak f = 0
  · rw [h, zero_mul]
    exact (sum_eq_zero fun x _ ↦ le_antisymm ((le_peak f x).trans_eq h) (hf x)).symm
  exact mul_div_cancel₀ _ h

private theorem mass_equiv {β : Type*} [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ) :
    mass (fun x ↦ f (e x)) = mass f := by
  unfold mass
  rw [Equiv.sum_comp e f]
  congr 1
  refine le_antisymm (sup'_le _ _ fun i _ ↦ le_peak f _) (sup'_le _ _ fun i _ ↦ ?_)
  simpa using le_peak (fun x ↦ f (e x)) (e.symm i)

private theorem integrable_mass {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → α → ℝ}
    (hf : ∀ z x, 0 ≤ f z x) (hc : ∀ x, Continuous fun z ↦ f z x) :
    Integrable (fun z ↦ mass (f z)) μ := by
  have hsum : Continuous (fun z ↦ ∑ x, f z x) := by fun_prop
  have hpeak : Continuous (fun z ↦ peak (f z)) :=
    Continuous.finset_sup'_apply (f := fun x z ↦ f z x) univ_nonempty fun x _ ↦ hc x
  refine Integrable.of_bound (hsum.measurable.div hpeak.measurable).aestronglyMeasurable
    (Fintype.card α) (Filter.Eventually.of_forall fun z ↦ ?_)
  change ‖mass (f z)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mass_nn (hf z))]
  exact mass_le (hf z)

private def signed (b : Bool) (j : ℝ) : ℝ := if b then j else -j

private def pair (s j : ℝ) (p : Bool → α → ℝ) (z : Bool × α) : ℝ :=
  p z.1 z.2 * exp (s * signed z.1 j)

private def winners (f : Bool × α → ℝ) (x : α) : ℝ := max (f (true, x)) (f (false, x))

private theorem peak_winners (f : Bool × α → ℝ) : peak (winners f) = peak f := by
  refine le_antisymm (sup'_le _ _ fun x _ ↦ max_le (le_peak f _) (le_peak f _))
    (sup'_le _ _ fun z _ ↦ ?_)
  refine le_trans ?_ (le_peak (winners f) z.2)
  rcases z with ⟨b, x⟩
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

omit [Nonempty α] in
private theorem loss_sum_le (f : Bool × α → ℝ) (b : Bool) :
    (∑ z, f z) - (∑ x, winners f x) ≤ ∑ x, f (b, x) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  cases b
  · exact sub_le_iff_le_add'.mpr (add_le_add_left (le_max_left _ _) _)
  · exact sub_le_iff_le_add.mpr (add_le_add_right (le_max_right _ _) _)

private theorem loss_le {p : Bool → α → ℝ} (hp : ∀ b x, 0 ≤ p b x) (s j : ℝ)
    (b c : Bool) {k : ℝ} (hk : 0 ≤ k)
    (h : peak (p b) * exp (s * signed b j) ≤ k * (peak (p c) * exp (s * signed c j))) :
    mass (pair s j p) - mass (winners (pair s j p)) ≤ k * mass (p b) := by
  have hpeak : peak (p c) * exp (s * signed c j) ≤ peak (pair s j p) := by
    obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (p c)
    rw [peak, hx]
    exact le_peak (pair s j p) (c, x)
  rw [mass, mass, peak_winners, ← sub_div]
  refine div_le_of_le_mul₀ (peak_nn fun z ↦ mul_nonneg (hp z.1 z.2) (exp_pos _).le)
    (mul_nonneg hk (mass_nn (hp b))) ?_
  refine (loss_sum_le _ b).trans ?_
  simp only [pair, ← sum_mul]
  rw [← peak_mul_mass (hp b)]
  calc
    _ = (peak (p b) * exp (s * signed b j)) * mass (p b) := by ring
    _ ≤ (k * peak (pair s j p)) * mass (p b) :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hpeak hk)) (mass_nn (hp b))
    _ = _ := by ring

/-- The suppression factor at distance `|j - t|` from the crossing of the two best scores. -/
def damping (s t j : ℝ) : ℝ := exp (-2 * s * |j - t|)

/-- Uniform bounds for both losing half-lines. The tie is allowed in either integral. -/
def HalfLineBound (μ : Measure ℝ) (s a : ℝ) : Prop :=
  ∀ t, (∫ j in Set.Iic t, damping s t j ∂μ) ≤ a ∧
    (∫ j in Set.Ici t, damping s t j ∂μ) ≤ a

variable {s a : ℝ} {μ : Measure ℝ}

private theorem integrable_damping [IsFiniteMeasure μ] (hs : 0 < s) (t : ℝ) :
    Integrable (damping s t) μ := by
  have hc : Continuous (damping s t) := by unfold damping; fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun j ↦ ?_)
  rw [damping, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)

private theorem HalfLineBound.nonneg (ha : HalfLineBound μ s a) : 0 ≤ a :=
  le_trans (integral_nonneg fun _ ↦ (exp_pos _).le) (ha 0).1

private theorem loss_pointwise {p : Bool → α → ℝ} (hp : ∀ b x, 0 ≤ p b x) (hs : 0 < s) :
    ∃ t : ℝ, ∀ j : ℝ, mass (pair s j p) - mass (winners (pair s j p)) ≤
      (Set.Iic t).indicator (damping s t) j * mass (p true) +
      (Set.Ici t).indicator (damping s t) j * mass (p false) := by
  have nn (t j : ℝ) (S : Set ℝ) (b : Bool) :
      0 ≤ S.indicator (damping s t) j * mass (p b) :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) _) (mass_nn (hp b))
  by_cases hz : ∃ b, peak (p b) = 0
  · obtain ⟨b, hb⟩ := hz
    refine ⟨0, fun j ↦ ?_⟩
    have h := loss_le hp s j b b (le_refl 0) (by simp [hb])
    rw [zero_mul] at h
    exact h.trans (add_nonneg (nn _ _ _ _) (nn _ _ _ _))
  have hpos (b) : 0 < peak (p b) :=
    lt_of_le_of_ne (peak_nn (hp b)) fun h ↦ hz ⟨b, h.symm⟩
  let t := (log (peak (p false)) - log (peak (p true))) / (2 * s)
  have ht : 2 * s * t = log (peak (p false)) - log (peak (p true)) :=
    mul_div_cancel₀ _ (by positivity)
  refine ⟨t, fun j ↦ ?_⟩
  rcases le_total j t with hj | hj
  · refine le_add_of_le_of_nonneg ?_ (nn _ _ _ _)
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hj)]
    apply loss_le hp s j true false (exp_pos _).le
    simp only [signed, ↓reduceIte, Bool.false_eq_true, abs_of_nonpos (sub_nonpos.mpr hj)]
    rw [← exp_log (hpos true), ← exp_log (hpos false), ← exp_add, ← exp_add, ← exp_add,
      exp_le_exp]
    linarith
  · refine le_add_of_nonneg_of_le (nn _ _ _ _) ?_
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr hj)]
    apply loss_le hp s j false true (exp_pos _).le
    simp only [signed, ↓reduceIte, Bool.false_eq_true, abs_of_nonneg (sub_nonneg.mpr hj)]
    rw [← exp_log (hpos true), ← exp_log (hpos false), ← exp_add, ← exp_add, ← exp_add,
      exp_le_exp]
    linarith

omit [Fintype α] [Nonempty α] in
private theorem pair_nn {p : Bool → α → ℝ} (hp : ∀ b x, 0 ≤ p b x) (s j : ℝ)
    (z : Bool × α) : 0 ≤ pair s j p z := mul_nonneg (hp z.1 z.2) (exp_pos _).le

omit [Fintype α] [Nonempty α] in
private theorem winners_nn {f : Bool × α → ℝ} (hf : ∀ z, 0 ≤ f z) (x : α) :
    0 ≤ winners f x := le_max_of_le_left (hf _)

private theorem integral_loss_le [IsProbabilityMeasure μ] (hs : 0 < s) (ha : HalfLineBound μ s a)
    {p : Bool → α → ℝ} (hp : ∀ b x, 0 ≤ p b x) :
    (∫ j, mass (pair s j p) - mass (winners (pair s j p)) ∂μ) ≤
      a * mass (p true) + a * mass (p false) := by
  obtain ⟨t, ht⟩ := loss_pointwise hp hs
  have hf : Integrable (fun j ↦ mass (pair s j p)) μ :=
    integrable_mass (fun j ↦ pair_nn hp s j) (by intro z; unfold pair signed; split <;> fun_prop)
  have hw : Integrable (fun j ↦ mass (winners (pair s j p))) μ :=
    integrable_mass (fun j ↦ winners_nn (pair_nn hp s j))
      (by intro x; simp [winners, pair, signed]; fun_prop)
  have h := integrable_damping (μ := μ) hs t
  have hl := (h.indicator (s := Set.Iic t) measurableSet_Iic).mul_const (mass (p true))
  have hr := (h.indicator (s := Set.Ici t) measurableSet_Ici).mul_const (mass (p false))
  refine (integral_mono (hf.sub hw) (hl.add hr) ht).trans ?_
  rw [integral_add' hl hr, integral_mul_const, integral_mul_const,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ici]
  exact add_le_add (mul_le_mul_of_nonneg_right (ha t).1 (mass_nn (hp true)))
    (mul_le_mul_of_nonneg_right (ha t).2 (mass_nn (hp false)))

private theorem integral_pair_le {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hs : 0 < s) (ha : HalfLineBound μ s a) {p : Ω → Bool → α → ℝ}
    (hp : ∀ y b x, 0 ≤ p y b x) (hc : ∀ b x, Continuous fun y ↦ p y b x)
    {B : ℝ} (hwin : ∀ j, (∫ y, mass (winners (pair s j (p y))) ∂ν) ≤ B)
    (hcol : ∀ b, (∫ y, mass (p y b) ∂ν) ≤ B) :
    (∫ z, mass (pair s z.1 (p z.2)) ∂μ.prod ν) ≤ (1 + 2 * a) * B := by
  let f (z : ℝ × Ω) := pair s z.1 (p z.2)
  let w (z : ℝ × Ω) := winners (f z)
  have cf (i) : Continuous fun z ↦ f z i := by
    unfold f pair signed
    split <;> fun_prop
  have hf : Integrable (fun z ↦ mass (f z)) (μ.prod ν) :=
    integrable_mass (fun z ↦ pair_nn (hp z.2) s z.1) cf
  have hw : Integrable (fun z ↦ mass (w z)) (μ.prod ν) :=
    integrable_mass (fun z ↦ winners_nn (pair_nn (hp z.2) s z.1))
      (fun x ↦ (cf (true, x)).max (cf (false, x)))
  have hW : (∫ z, mass (w z) ∂μ.prod ν) ≤ B := by
    rw [integral_prod _ hw]
    simpa using integral_mono hw.integral_prod_left (integrable_const B) hwin
  have hi (b) : Integrable (fun y ↦ mass (p y b)) ν :=
    integrable_mass (fun y ↦ hp y b) (hc b)
  have hL : (∫ z, mass (f z) ∂μ.prod ν) - (∫ z, mass (w z) ∂μ.prod ν) ≤ a * B + a * B := by
    rw [← integral_sub' hf hw, integral_prod_symm _ (hf.sub hw)]
    have h₁ := (hi true).const_mul a
    have h₂ := (hi false).const_mul a
    refine (integral_mono (hf.sub hw).integral_prod_right (h₁.add h₂)
      (fun y ↦ integral_loss_le hs ha (hp y))).trans ?_
    rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcol true) ha.nonneg)
      (mul_le_mul_of_nonneg_left (hcol false) ha.nonneg)
  change (∫ z, mass (f z) ∂μ.prod ν) ≤ _
  linarith

variable {n : ℕ}

/-- Each Boolean coordinate specifies the sign of its random field. -/
def field (J : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, if x i then J i else -J i

private def weights (s : ℝ) (u : (Fin n → Bool) → ℝ) (J : Fin n → ℝ) (x : Fin n → Bool) :
    ℝ := u x * exp (s * field J x)

private theorem weights_cont (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    Continuous fun J ↦ weights s u J x := by
  unfold weights field
  refine continuous_const.mul (Continuous.rexp (continuous_const.mul ?_))
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

private theorem weights_split (u : (Fin (n + 1) → Bool) → ℝ) (J : Fin (n + 1) → ℝ) :
    mass (weights s u J) =
      mass (pair s (J 0) (fun b ↦ weights s (fun x ↦ u (Fin.cons b x)) (fun i ↦ J i.succ))) := by
  rw [← mass_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))]
  congr 1
  funext z
  simp only [Fin.consEquiv_apply, weights, field, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_add, exp_add, pair, signed]
  ring

private theorem winners_weights (u : Bool → (Fin n → Bool) → ℝ) (J : Fin n → ℝ) (j : ℝ) :
    winners (pair s j (fun b ↦ weights s (u b) J)) = weights s (winners (pair s j u)) J := by
  funext x
  simp only [winners, pair, weights, max_mul_of_nonneg _ _ (exp_pos _).le]
  congr 1 <;> ring

private theorem integral_weights_le (hs : 0 < s) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (a : Fin n → ℝ) (ha : ∀ i, HalfLineBound (μ i) s (a i))
    (u : (Fin n → Bool) → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (∫ J, mass (weights s u J) ∂Measure.pi μ) ≤ ∏ i, (1 + 2 * a i) := by
  induction n with
  | zero =>
    have h : ∀ J, mass (weights s u J) ≤ 1 := by
      intro J
      simpa using mass_le (f := weights s u J) fun x ↦ mul_nonneg (hu x) (exp_pos _).le
    simpa using integral_mono_of_nonneg (μ := Measure.pi μ)
      (Filter.Eventually.of_forall fun J ↦
        mass_nn (f := weights s u J) fun x ↦ mul_nonneg (hu x) (exp_pos _).le)
      (integrable_const 1) (Filter.Eventually.of_forall h)
  | succ n ih =>
    let v := fun (b : Bool) (x : Fin n → Bool) ↦ u (Fin.cons b x)
    let ν := fun i : Fin n ↦ μ i.succ
    let p := fun (J : Fin n → ℝ) (b : Bool) ↦ weights s (v b) J
    let f := fun z : ℝ × (Fin n → ℝ) ↦ mass (pair s z.1 (p z.2))
    have hmp := (measurePreserving_piFinSuccAbove (α := fun _ ↦ ℝ) μ 0).integral_comp' f
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.zero_succAbove] at hmp
    rw [Fin.prod_univ_succ]
    calc
      _ = ∫ z, f z ∂(μ 0).prod (Measure.pi ν) := by
        rw [← hmp]
        exact integral_congr_ae (Filter.Eventually.of_forall fun J ↦ weights_split u J)
      _ ≤ _ := by
        refine integral_pair_le (p := p) hs (ha 0)
          (fun _ _ _ ↦ mul_nonneg (hu _) (exp_pos _).le)
          (fun b x ↦ weights_cont (v b) x) ?_ ?_
        · intro j
          simp only [p, winners_weights]
          exact ih ν (fun i ↦ a i.succ) (fun i ↦ ha i.succ) _
            (winners_nn (pair_nn (fun _ _ ↦ hu _) s j))
        · intro b
          exact ih ν (fun i ↦ a i.succ) (fun i ↦ ha i.succ) (v b) fun _ ↦ hu _

/-- Offset plus signed independent fields. -/
def score (u : (Fin n → Bool) → ℝ) (J : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  u x + field J x

variable {S : Finset (Fin n → Bool)}

/-- Partition function normalized by the largest term on the allowed subset of the cube. -/
def partition (s : ℝ) (hS : S.Nonempty) (u : (Fin n → Bool) → ℝ) (J : Fin n → ℝ) : ℝ :=
  ∑ x ∈ S, exp (-s * (S.sup' hS (score u J) - score u J x))

private theorem partition_eq_mass (hs : 0 < s) (hS : S.Nonempty)
    (u : (Fin n → Bool) → ℝ) (J : Fin n → ℝ) :
    partition s hS u J =
      mass (weights s (fun x ↦ if x ∈ S then exp (s * u x) else 0) J) := by
  let f := fun x ↦ if x ∈ S then exp (s * score u J x) else 0
  have hf : weights s (fun x ↦ if x ∈ S then exp (s * u x) else 0) J = f := by
    ext x
    by_cases hx : x ∈ S <;> simp [f, hx, score, weights, mul_add, exp_add]
  have hpeak : peak f = exp (s * S.sup' hS (score u J)) := by
    refine le_antisymm (sup'_le _ _ fun x _ ↦ ?_) ?_
    · unfold f
      split
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sup' _ ‹x ∈ S›) hs.le)
      exact (exp_pos _).le
    · obtain ⟨x, hx, he⟩ := exists_mem_eq_sup' hS (score u J)
      rw [he]
      simpa only [f, ite_eq_left hx] using le_peak f x
  rw [hf, mass, hpeak, show (∑ x, f x) = ∑ x ∈ S, exp (s * score u J x) by
    simp only [f, sum_ite_mem, univ_inter], sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← exp_sub]
  congr 1
  ring

/-- The normalized sum is integrable under any finite joint law, even for heavy-tailed fields. -/
theorem integrable_partition (hs : 0 < s) (hS : S.Nonempty) (u : (Fin n → Bool) → ℝ)
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν] : Integrable (partition s hS u) ν := by
  rw [funext (partition_eq_mass hs hS u)]
  refine integrable_mass ?_ (weights_cont _)
  intro J x
  simp only [weights]
  split <;> positivity

/-- Binary perturbation bound with separate one-sided Laplace moment estimates. -/
theorem integral_partition_le_of_halfLine (hs : 0 < s) (hS : S.Nonempty)
    (u : (Fin n → Bool) → ℝ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (a : Fin n → ℝ) (ha : ∀ i, HalfLineBound (μ i) s (a i)) :
    (∫ J, partition s hS u J ∂Measure.pi μ) ≤ ∏ i, (1 + 2 * a i) := by
  simp_rw [partition_eq_mass hs hS]
  apply integral_weights_le hs μ a ha
  intro x
  split
  · exact (exp_pos _).le
  exact le_rfl

/-- Uniform Laplace moment of the distance to any fixed center. -/
def moment (μ : Measure ℝ) (s : ℝ) : ℝ := ⨆ t, ∫ j, damping s t j ∂μ

theorem halfLineBound_moment [IsProbabilityMeasure μ] (hs : 0 < s) :
    HalfLineBound μ s (moment μ s) := by
  have h (t : ℝ) : (∫ j, damping s t j ∂μ) ≤ 1 := by
    have hle (j : ℝ) : damping s t j ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    simpa using integral_mono (integrable_damping (μ := μ) hs t) (integrable_const 1) hle
  intro t
  have hbound : (∫ j, damping s t j ∂μ) ≤ moment μ s :=
    le_ciSup (f := fun t ↦ ∫ j, damping s t j ∂μ) ⟨1, Set.forall_mem_range.mpr h⟩ t
  have hset (A : Set ℝ) : (∫ j in A, damping s t j ∂μ) ≤ moment μ s :=
    (setIntegral_le_integral (integrable_damping hs t)
      (Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le)).trans hbound
  exact ⟨hset _, hset _⟩

/-- Independent binary-coordinate perturbations, with arbitrary real offsets and marginal laws. -/
theorem integral_partition_le (hs : 0 < s) (hS : S.Nonempty) (u : (Fin n → Bool) → ℝ)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (∫ J, partition s hS u J ∂Measure.pi μ) ≤ ∏ i, (1 + 2 * moment (μ i) s) :=
  integral_partition_le_of_halfLine hs hS u μ _ fun _ ↦ halfLineBound_moment hs

/-- A density bounded by `ρ` gives at most `ρ / (2 * s)` on each losing half-line. -/
theorem halfLineBound_of_le_volume (hs : 0 < s) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : μ ≤ ENNReal.ofReal ρ • volume) : HalfLineBound μ s (ρ / (2 * s)) := by
  intro t
  have bound (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ)
      (he : Set.EqOn (damping s t) (fun j ↦ exp (c * j) / exp (c * t)) A)
      (hi : IntegrableOn (fun j ↦ exp (c * j)) A)
      (hv : (∫ j in A, exp (c * j)) = exp (c * t) / (2 * s)) :
      (∫ j in A, damping s t j ∂μ) ≤ ρ / (2 * s) := by
    have hm := Measure.restrict_mono_measure hμ A
    rw [Measure.restrict_smul] at hm
    rw [setIntegral_congr_fun hA he]
    refine (integral_mono_measure hm
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (exp_pos _).le (exp_pos _).le)
      ((hi.div_const _).smul_measure ENNReal.ofReal_ne_top)).trans ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal hρ, smul_eq_mul, integral_div, hv,
      div_right_comm, div_self (exp_ne_zero _), ← mul_div_assoc, mul_one]
  have hpos : 0 < 2 * s := by positivity
  have hneg : -(2 * s) < 0 := neg_neg_of_pos hpos
  constructor
  · refine bound _ measurableSet_Iic (2 * s) ?_
      (integrableOn_exp_mul_Iic hpos t) (integral_exp_mul_Iic hpos t)
    intro j hj
    simp only [damping, abs_of_nonpos (sub_nonpos.mpr (Set.mem_Iic.mp hj)), ← exp_sub]
    congr 1
    ring
  · refine bound _ measurableSet_Ici (-(2 * s)) ?_ ?_ ?_
    · intro j hj
      simp only [damping, abs_of_nonneg (sub_nonneg.mpr (Set.mem_Ici.mp hj)), ← exp_sub]
      congr 1
      ring
    · exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi hneg t)
    · rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hneg, neg_div_neg_eq]

/-- Sharper perturbation bound when all marginal densities are bounded by `ρ`. -/
theorem integral_partition_le_of_le_volume (hs : 0 < s) (hS : S.Nonempty)
    (u : (Fin n → Bool) → ℝ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hμ : ∀ i, μ i ≤ ENNReal.ofReal ρ • volume) :
    (∫ J, partition s hS u J ∂Measure.pi μ) ≤ (1 + ρ / s) ^ n := by
  have h : 2 * (ρ / (2 * s)) = ρ / s := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [h, prod_const, card_univ, Fintype.card_fin] using
    integral_partition_le_of_halfLine hs hS u μ (fun _ ↦ ρ / (2 * s))
      fun i ↦ halfLineBound_of_le_volume hs hρ (hμ i)

end StatMech.PerturbedPartition
