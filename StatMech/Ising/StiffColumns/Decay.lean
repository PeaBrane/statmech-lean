module

public import StatMech.Ising.StiffColumns.GoodPairs
public import StatMech.Ising.StiffColumns.Independence

/-! Decay of correlations on a strip of fixed width from independent good pairs of columns. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real NNReal Finset
namespace StatMech.StiffColumns

variable {N m : ℕ}

scoped instance isProbabilityMeasure_disorder (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (ν : Fin N → Fin m → Measure ℝ) [∀ x y, IsProbabilityMeasure (ν x y)] :
    IsProbabilityMeasure (disorder μ ν) := by
  unfold disorder
  infer_instance

/-- The variables that decide whether `(q, r)` is a good pair. -/
def block (p q r : Fin N) : Set (Fin N ⊕ Fin N) := {.inl q, .inl r, .inr p, .inr q, .inr r}

theorem measurable_blockColumns (p q r : Fin N) :
    Measurable[⨆ j ∈ block p q r, MeasurableSpace.pi.comap (column (m := m) j)]
      (blockColumns (m := m) p q r) := by
  have h (j : Fin N ⊕ Fin N) (hj : j ∈ block p q r) :
      Measurable[⨆ j ∈ block p q r, MeasurableSpace.pi.comap (column (m := m) j)]
        (column (m := m) j) :=
    (comap_measurable _).mono (le_iSup₂_of_le j hj le_rfl) le_rfl
  have h1 := h (.inl q) (by simp [block])
  have h2 := h (.inl r) (by simp [block])
  have h3 := h (.inr p) (by simp [block])
  have h4 := h (.inr q) (by simp [block])
  have h5 := h (.inr r) (by simp [block])
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))

/-- Decay at fixed width: each of the `n / 4` disjoint pairs of columns between two sites is good
with probability at least `π² / 2`, independently, and then contributes a factor
`1 - exp (-2 v) / 2`. -/
theorem integral_abs_corr_le_pow {closed : Bool} {β s ρ v M : ℝ} {k : ℕ} (hβ : 0 < β)
    (hs : 0 < s) (hv : 0 ≤ v) {A : ℝ≥0} (hA : 0 < A)
    (hq : 2 ^ m * exp (4 * β * (3 * A * m) - β * (2 * s * k)) ≤ 1 / 4)
    (hM : ∀ v : Fin m → ℝ, Stiff closed s ρ v → (#(shapes closed s k v) : ℝ) ≤ M)
    (hsmall : 3 * exp (-m) + M ^ 2 * (2 * exp (-(v / β) ^ 2 / (2 * (m * A ^ 2)))) ≤ 1 / 2)
    (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] (ν : Fin N → Fin m → Measure ℝ)
    [∀ x y, IsProbabilityMeasure (ν x y)] (hν : ∀ x y, HasSubgaussianMGF id (A ^ 2) (ν x y))
    (a b : Site N m) :
    ∫ J, |corr β closed J.1 J.2 a b| ∂disorder μ ν ≤
      (1 - exp (-2 * v) * stiffProb closed s ρ μ ^ 2 / 4) ^ (((b.1 : ℕ) - a.1) / 4) := by
  classical
  set K := ((b.1 : ℕ) - a.1) / 4 with hK
  have hb := b.1.2
  let p (i : Fin K) : Fin N := ⟨a.1 + 4 * i, by omega⟩
  let q (i : Fin K) : Fin N := ⟨a.1 + 4 * i + 1, by omega⟩
  let r (i : Fin K) : Fin N := ⟨a.1 + 4 * i + 2, by omega⟩
  let G (i : Fin K) : Set ((Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)) :=
    blockColumns (p i) (q i) (r i) ⁻¹' goodSet closed β s ρ k (3 * A * m) v
  let c := exp (-2 * v) / 2
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 := by
    have : exp (-2 * v) ≤ 1 := exp_le_one_iff.2 (by linarith)
    simp only [c]
    linarith
  let g : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) → ℝ :=
    fun x ↦ 1 - c * (goodSet closed β s ρ k (3 * A * m) v).indicator 1 x
  have hg : Measurable g :=
    (((measurable_const (a := (1 : ℝ))).indicator (measurableSet_goodSet _ _ _ _ _ _ _)).const_mul
      c).const_sub 1
  let F (i : Fin K) (J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)) : ℝ :=
    g (blockColumns (p i) (q i) (r i) J)
  have hF (i : Fin K) (J) : F i J = if J ∈ G i then 1 - c else 1 := by
    by_cases h : J ∈ G i
    · have h' : blockColumns (p i) (q i) (r i) J ∈ goodSet closed β s ρ k (3 * A * m) v := h
      simp [F, g, h, h']
    · have h' : blockColumns (p i) (q i) (r i) J ∉ goodSet closed β s ρ k (3 * A * m) v := h
      simp [F, g, h, h']
  have hF0 (i : Fin K) (J) : 0 ≤ F i J ∧ F i J ≤ 1 := by
    rw [hF]
    split_ifs <;> constructor <;> linarith
  have hFm (i : Fin K) : Measurable[⨆ j ∈ block (p i) (q i) (r i),
      MeasurableSpace.pi.comap (column (m := m) j)] (F i) :=
    hg.comp (measurable_blockColumns _ _ _)
  have hFm' (i : Fin K) : Measurable (F i) := by
    refine (hFm i).mono (iSup₂_le fun j _ ↦ (measurable_column j).comap_le) le_rfl
  have hpt (J : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ)) :
      |corr β closed J.1 J.2 a b| ≤ ∏ i, F i J := by
    let T : Finset (Fin K) := univ.filter fun i ↦ J ∈ G i
    have hinj : Function.Injective q := fun i j h ↦ by
      have := congrArg Fin.val h
      simp only [q] at this
      exact Fin.ext (by omega)
    have h1 := abs_corr_le_pow (closed := closed) (V := J.1) (H := J.2)
      (q := 2 ^ m * exp (4 * β * (3 * A * m) - β * (2 * s * k))) (v := v) (β := β)
      (by positivity) hv a b (T.image q) (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx x' hx' ↦ ?_
    · rw [card_image_of_injective _ hinj] at h1
      refine h1.trans ?_
      simp_rw [hF]
      rw [← prod_filter, prod_const]
      have h2 : exp (-2 * v) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h3 := exp_pos (-2 * v)
      have h4 : 0 ≤ 2 ^ m * exp (4 * β * (3 * A * m) - β * (2 * s * k)) := by positivity
      refine pow_le_pow_left₀ (by nlinarith) ?_ _
      simp only [c]
      nlinarith
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      simp only [Fin.le_def, Fin.lt_def, q]
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact ⟨r i, goodPair_of_mem hβ.le hs (by positivity) (p := p i) rfl rfl (mem_filter.1 hi).2⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx'
      simp only [q]
      omega
  have hint : Integrable (fun J ↦ ∏ i, F i J) (disorder μ ν) := by
    refine Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦ hFm' i).aestronglyMeasurable
      1 (.of_forall fun J ↦ ?_)
    rw [norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ ↦ (hF0 i J).1)]
    exact prod_le_one₀ (fun i _ ↦ (hF0 i J).1) fun i _ ↦ (hF0 i J).2
  have hmean (i : Fin K) : ∫ J, F i J ∂disorder μ ν ≤
      1 - exp (-2 * v) * stiffProb closed s ρ μ ^ 2 / 4 := by
    have hGm : MeasurableSet (G i) := by
      refine (measurableSet_goodSet _ _ _ _ _ _ _).preimage ?_
      unfold blockColumns
      fun_prop
    have h1 : ∫ J, F i J ∂disorder μ ν = 1 - c * (disorder μ ν).real (G i) := by
      have h2 : F i = fun J ↦ 1 - c * (G i).indicator (fun _ ↦ (1 : ℝ)) J := by
        funext J
        rw [hF]
        by_cases h : J ∈ G i <;> simp [h]
      have h3 : Integrable ((G i).indicator fun _ ↦ (1 : ℝ)) (disorder μ ν) :=
        (integrable_const (1 : ℝ)).indicator hGm
      rw [h2, integral_sub (integrable_const _) (h3.const_mul c), integral_const_mul]
      rw [integral_indicator_const _ hGm]
      simp
    have h4 : stiffProb closed s ρ μ ^ 2 / 2 ≤ (disorder μ ν).real (G i) := by
      refine half_stiffProb_sq_le μ ν (fun h ↦ ?_) fun V hV hV' ↦
        (measureReal_not_good_le hβ hv hA ν hν (p i) (q i) (r i) hV hV' (hM _ hV)
          (hM _ hV')).trans hsmall
      have := congrArg Fin.val h
      simp only [q, r] at this
      omega
    rw [h1]
    have := mul_le_mul_of_nonneg_left h4 hc0.le
    simp only [c] at this ⊢
    linarith
  calc ∫ J, |corr β closed J.1 J.2 a b| ∂disorder μ ν
      ≤ ∫ J, ∏ i, F i J ∂disorder μ ν :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hint (.of_forall hpt)
    _ = ∏ i, ∫ J, F i J ∂disorder μ ν := by
        refine integral_prod_blocks measurable_column (iIndepFun_column μ ν)
          (fun i ↦ block (p i) (q i) (r i)) F hFm univ fun i _ j _ hij ↦ ?_
        have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        rw [Set.disjoint_left]
        intro x hx hx'
        simp only [block, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp only [p, q, r, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.mk.injEq, or_false,
            false_or] at hx' <;> omega
    _ ≤ ∏ _i : Fin K, (1 - exp (-2 * v) * stiffProb closed s ρ μ ^ 2 / 4) :=
        prod_le_prod₀ (fun i _ ↦ integral_nonneg fun J ↦ (hF0 i J).1) fun i _ ↦ hmean i
    _ = _ := by simp

end StatMech.StiffColumns
