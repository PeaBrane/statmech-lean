module

public import StatMech.Ising.StiffColumns.Resampling
public import StatMech.Ising.StiffColumns.Walls
public import StatMech.Ising.StiffColumns.Moments

/-! Two neighboring stiff columns form a good pair with conditional probability at least one
half. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset
namespace StatMech.StiffColumns

variable {N m : ℕ}

/-- The good values of the vertical couplings of two neighboring columns `x`, `x + 1` and of the
horizontal couplings to the right of `x - 1`, `x` and `x + 1`. -/
def goodSet (closed : Bool) (β s ρ : ℝ) (k : ℕ) (B v : ℝ) :
    Set ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) :=
  {c | Stiff closed s ρ c.1 ∧ Stiff closed s ρ c.2.1 ∧ ∑ y, |c.2.2.1 y| ≤ B ∧
    ∑ y, |c.2.2.2.1 y| ≤ B ∧ ∑ y, |c.2.2.2.2 y| ≤ B ∧
    ∀ φ φ', φ ∈ shapes closed s k c.1 → φ' ∈ shapes closed s k c.2.1 →
      |β * pairScore c.2.2.2.1 φ φ'| ≤ v}

theorem measurable_card_filter {E : Type*} [MeasurableSpace E] (T : Finset (Fin m))
    {p : E → Fin m → Prop} [∀ x, DecidablePred (p x)] (hp : ∀ y, MeasurableSet {x | p x y}) :
    Measurable fun x ↦ #(T.filter (p x)) := by
  simp_rw [card_filter]
  exact Finset.measurable_fun_sum _ fun y _ ↦
    Measurable.ite (hp y) measurable_const measurable_const

theorem measurable_abs_eval (y : Fin m) : Measurable fun v : Fin m → ℝ ↦ |v y| :=
  continuous_abs.measurable.comp (measurable_pi_apply y)

theorem measurableSet_sum_abs_le (B : ℝ) : MeasurableSet {h : Fin m → ℝ | ∑ y, |h y| ≤ B} :=
  measurableSet_le (Finset.measurable_fun_sum _ fun y _ ↦ measurable_abs_eval y) measurable_const

theorem measurableSet_stiff (closed : Bool) (s ρ : ℝ) :
    MeasurableSet {v : Fin m → ℝ | Stiff closed s ρ v} := by
  refine measurableSet_le (measurable_from_top.comp
    (measurable_card_filter _ fun y ↦ ?_)) measurable_const
  exact measurableSet_lt (measurable_abs_eval y) measurable_const

theorem measurableSet_mem_shapes (closed : Bool) (s : ℝ) (k : ℕ) (φ : Fin m → Bool) :
    MeasurableSet {v : Fin m → ℝ | φ ∈ shapes closed s k v} := by
  have h : {v : Fin m → ℝ | φ ∈ shapes closed s k v} = {v | #(violations closed s v φ) ≤ k} := by
    ext v
    simp [shapes]
  rw [h]
  refine measurableSet_le (measurable_card_filter _ fun y ↦ ?_) measurable_const
  exact (measurableSet_le measurable_const (measurable_abs_eval y)).inter
    (measurableSet_lt ((measurable_pi_apply y).mul_const _) measurable_const)

theorem measurable_pairScore (φ φ' : Fin m → Bool) :
    Measurable fun h : Fin m → ℝ ↦ pairScore h φ φ' := by
  unfold pairScore
  fun_prop

theorem measurableSet_goodSet (closed : Bool) (β s ρ : ℝ) (k : ℕ) (B v : ℝ) :
    MeasurableSet (goodSet (m := m) closed β s ρ k B v) := by
  have h3 : Measurable fun c : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
      (Fin m → ℝ) ↦ c.2.2.2.1 := by fun_prop
  have h1 : Measurable fun v : Fin m → ℝ ↦ Stiff closed s ρ v :=
    measurableSet_setOfPred.1 (measurableSet_stiff closed s ρ)
  have h2 : Measurable fun h : Fin m → ℝ ↦ ∑ y, |h y| ≤ B :=
    measurableSet_setOfPred.1 (measurableSet_sum_abs_le B)
  have h4 (φ : Fin m → Bool) : Measurable fun v : Fin m → ℝ ↦ φ ∈ shapes closed s k v :=
    measurableSet_setOfPred.1 (measurableSet_mem_shapes closed s k φ)
  refine measurableSet_setOfPred.2 ((h1.comp measurable_fst).and <|
    (h1.comp (measurable_fst.comp measurable_snd)).and <| (h2.comp (by fun_prop)).and <|
    (h2.comp h3).and <| (h2.comp (by fun_prop)).and <| Measurable.forall fun φ ↦
    Measurable.forall fun φ' ↦ Measurable.imp ((h4 φ).comp measurable_fst) <|
    Measurable.imp ((h4 φ').comp (measurable_fst.comp measurable_snd)) ?_)
  refine measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)
  exact continuous_abs.measurable.comp (((measurable_pairScore φ φ').comp h3).const_mul β)

/-- The couplings that decide whether `(q, r)` is a good pair. -/
def blockColumns (p q r : Fin N) (J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  (J.1 q, J.1 r, J.2 p, J.2 q, J.2 r)

theorem goodPair_of_mem {closed : Bool} {β s ρ B v : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hs : 0 < s)
    (hB : 0 ≤ B) {p q r : Fin N} (hq : (q : ℕ) = p + 1) (hr : (r : ℕ) = q + 1)
    {J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)}
    (hJ : blockColumns p q r J ∈ goodSet closed β s ρ k B v) :
    GoodPair β closed J.1 J.2 (2 ^ m * exp (4 * β * B - β * (2 * s * k))) v q r := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hJ
  simp only [blockColumns] at h1 h2 h3 h4
  obtain ⟨τ, hτ⟩ := exists_best closed hs (J.1 q) k
  obtain ⟨τ', hτ'⟩ := exists_best closed hs (J.1 r) k
  refine ⟨hr, (shapes closed s k (J.1 q) : Set _), (shapes closed s k (J.1 r) : Set _), ?_, ?_,
    fun φ hφ φ' hφ' ↦ h4 φ φ' hφ hφ'⟩
  · refine typical_of_columnScore hβ hB closed J.1 J.2 q (fun x' hx' ↦ ?_) τ _ hτ
    rcases hx' with rfl | hx'
    · exact h2
    · rwa [show x' = p from Fin.ext (by omega)]
  · refine typical_of_columnScore hβ hB closed J.1 J.2 r (fun x' hx' ↦ ?_) τ' _ hτ'
    rcases hx' with rfl | hx'
    · exact h3
    · rwa [show x' = q from Fin.ext (by omega)]

/-- Given two stiff columns, the horizontal couplings make them a good pair except with probability
`3 e^(-m) + 2 M² exp (-(v/β)² / (2 m A²))`, where `M` bounds the number of shapes. -/
theorem measureReal_not_good_le {closed : Bool} {β s ρ v M : ℝ} {k : ℕ} (hβ : 0 < β)
    (hv : 0 ≤ v) {A : ℝ≥0} (hA : 0 < A) (ν : Fin N → Fin m → Measure ℝ)
    [∀ x y, IsProbabilityMeasure (ν x y)] (hν : ∀ x y, HasSubgaussianMGF id (A ^ 2) (ν x y))
    (p q r : Fin N) {V : Fin N → Fin m → ℝ} (hq : Stiff closed s ρ (V q))
    (hr : Stiff closed s ρ (V r)) (hMq : (#(shapes closed s k (V q)) : ℝ) ≤ M)
    (hMr : (#(shapes closed s k (V r)) : ℝ) ≤ M) :
    (Measure.pi fun x ↦ Measure.pi (ν x)).real
      {H | blockColumns p q r (V, H) ∉ goodSet closed β s ρ k (3 * A * m) v} ≤
      3 * exp (-m) + M ^ 2 * (2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2)))) := by
  classical
  set P := Measure.pi fun x ↦ Measure.pi (ν x) with hP
  have hev (x : Fin N) {U : Set (Fin m → ℝ)} (hU : MeasurableSet U) :
      P.real {H | H x ∈ U} = (Measure.pi (ν x)).real U := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact (measurePreserving_eval (fun x ↦ Measure.pi (ν x)) x).measure_preimage
      hU.nullMeasurableSet
  have h1 (x : Fin N) : P.real {H | ¬ ∑ y, |H x y| ≤ 3 * A * m} ≤ exp (-m) := by
    refine (hev x (U := {h | ¬ ∑ y, |h y| ≤ 3 * A * m}) ?_).trans_le
      (measureReal_sum_abs_gt hA (ν x) (hν x))
    exact (measurableSet_sum_abs_le _).compl
  have h2 (φ φ' : Fin m → Bool) : P.real {H | ¬ |β * pairScore (H q) φ φ'| ≤ v} ≤
      2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2))) := by
    refine (hev q (U := {h | ¬ |β * pairScore h φ φ'| ≤ v}) ?_).trans_le
      (measureReal_abs_sum_gt hβ hv (ν q) (hν q) _ fun y ↦ sign_mul_sign_abs _ _)
    exact (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pairScore φ φ').const_mul β)) measurable_const).compl
  let D := shapes closed s k (V q) ×ˢ shapes closed s k (V r)
  have h3 : {H | blockColumns p q r (V, H) ∉ goodSet closed β s ρ k (3 * A * m) v} ⊆
      ({H | ¬ ∑ y, |H p y| ≤ 3 * A * m} ∪ {H | ¬ ∑ y, |H q y| ≤ 3 * A * m} ∪
        {H | ¬ ∑ y, |H r y| ≤ 3 * A * m}) ∪
        ⋃ c ∈ D, {H | ¬ |β * pairScore (H q) c.1 c.2| ≤ v} := by
    intro H hH
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not,
      D, mem_product, Prod.forall] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    exact hH ⟨hq, hr, c1, c2, c3, fun φ φ' hφ hφ' ↦ c4 φ φ' ⟨hφ, hφ'⟩⟩
  have h4 : P.real (⋃ c ∈ D, {H | ¬ |β * pairScore (H q) c.1 c.2| ≤ v}) ≤
      M ^ 2 * (2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2)))) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun c _ ↦ h2 c.1 c.2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [card_product, Nat.cast_mul, sq]
    exact mul_le_mul hMq hMr (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hMq)
  calc _ ≤ _ := measureReal_mono h3
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (P.real {H | ¬ ∑ y, |H p y| ≤ 3 * A * m} + P.real {H | ¬ ∑ y, |H q y| ≤ 3 * A * m} +
          P.real {H | ¬ ∑ y, |H r y| ≤ 3 * A * m}) + _ := by
        gcongr
        exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ _ := by linarith [h1 p, h1 q, h1 r]

/-- If good pairs are likely given stiffness, they have probability at least `π² / 2`. -/
theorem half_stiffProb_sq_le {closed : Bool} {β s ρ B v : ℝ} {k : ℕ} (μ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ] (ν : Fin N → Fin m → Measure ℝ)
    [∀ x y, IsProbabilityMeasure (ν x y)] {p q r : Fin N} (hqr : q ≠ r)
    (h : ∀ V : Fin N → Fin m → ℝ, Stiff closed s ρ (V q) → Stiff closed s ρ (V r) →
      (Measure.pi fun x ↦ Measure.pi (ν x)).real
        {H | blockColumns p q r (V, H) ∉ goodSet closed β s ρ k B v} ≤ 1 / 2) :
    stiffProb closed s ρ μ ^ 2 / 2 ≤
      (disorder μ ν).real (blockColumns p q r ⁻¹' goodSet closed β s ρ k B v) := by
  classical
  set P := Measure.pi fun x ↦ Measure.pi (ν x) with hP
  let Q : Measure (Fin N → Fin m → ℝ) := Measure.pi fun _ ↦ μ
  let U : Set (Fin m → ℝ) := {v | Stiff closed s ρ v}
  have hU : MeasurableSet U := measurableSet_stiff closed s ρ
  let S : Set (Fin N → Fin m → ℝ) := {V | V q ∈ U ∧ V r ∈ U}
  have hS : MeasurableSet S := (hU.preimage (measurable_pi_apply q)).inter
    (hU.preimage (measurable_pi_apply r))
  have hG : MeasurableSet (blockColumns p q r ⁻¹' goodSet (m := m) closed β s ρ k B v) :=
    (measurableSet_goodSet closed β s ρ k B v).preimage (by unfold blockColumns; fun_prop)
  have hQS : Q S = μ U * μ U := by
    have h1 : S = Set.univ.pi fun x ↦ if x = q ∨ x = r then U else Set.univ := by
      ext V
      simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hV x ↦ ?_, fun hV ↦ ⟨by simpa using hV q, by simpa using hV r⟩⟩
      split_ifs with hx
      · rcases hx with rfl | rfl
        exacts [hV.1, hV.2]
      · trivial
    rw [h1, Measure.pi_pi]
    have h2 (x : Fin N) : μ (if x = q ∨ x = r then U else Set.univ) =
        if x ∈ ({q, r} : Finset (Fin N)) then μ U else 1 := by
      simp only [mem_insert, mem_singleton]
      split_ifs <;> simp
    simp_rw [h2]
    rw [prod_ite_mem, univ_inter, prod_pair hqr]
  have h3 : ENNReal.ofReal (1 / 2) * Q S ≤
      disorder μ ν (blockColumns p q r ⁻¹' goodSet closed β s ρ k B v) := by
    rw [disorder, Measure.prod_apply hG, ← setLIntegral_const]
    refine (setLIntegral_mono' hS fun V hV ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have h4 := h V hV.1 hV.2
    have hm : MeasurableSet (Prod.mk V ⁻¹'
        (blockColumns p q r ⁻¹' goodSet (m := m) closed β s ρ k B v)) := measurable_prodMk_left hG
    have h5 := probReal_compl_eq_one_sub (μ := P) hm
    have h6 : (1 : ℝ) / 2 ≤ P.real (Prod.mk V ⁻¹'
        (blockColumns p q r ⁻¹' goodSet (m := m) closed β s ρ k B v)) := by
      have : P.real (Prod.mk V ⁻¹' (blockColumns p q r ⁻¹' goodSet (m := m) closed β s ρ k B v))ᶜ ≤
        1 / 2 := h4
      linarith
    exact ENNReal.ofReal_le_of_le_toReal h6
  have hp : IsProbabilityMeasure (disorder μ ν) := by unfold disorder; infer_instance
  have h7 := ENNReal.toReal_mono (measure_ne_top (disorder μ ν) _) h3
  rw [hQS, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h7
  calc stiffProb closed s ρ μ ^ 2 / 2 = 1 / 2 * ((μ U).toReal * (μ U).toReal) := by
        simp only [stiffProb, measureReal_def, U]
        ring
    _ ≤ _ := h7

end StatMech.StiffColumns
