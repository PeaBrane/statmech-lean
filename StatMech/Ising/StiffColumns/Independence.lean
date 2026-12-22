module

public import StatMech.Ising.StiffColumns.Defs
public import Mathlib.Probability.Independence.Integration

/-! Functions of disjoint blocks of columns are independent under the law of the couplings. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace StatMech.StiffColumns

/-- The mean of a product of functions of disjoint blocks of independent variables. -/
theorem integral_prod_blocks {Ω ι κ E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (S : κ → Set ι) (F : κ → Ω → ℝ)
    (hF : ∀ i, Measurable[⨆ j ∈ S i, mE.comap (X j)] (F i)) (T : Finset κ)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    ∫ ω, ∏ i ∈ T, F i ω ∂P = ∏ i ∈ T, ∫ ω, F i ω ∂P := by
  classical
  have hle (U : Set ι) : ⨆ j ∈ U, mE.comap (X j) ≤ mΩ := iSup₂_le fun j _ ↦ (hX j).comap_le
  induction T using Finset.induction_on with
  | empty => simp
  | insert k T hk ih =>
    have ih := ih fun i hi j hj ↦ hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    let U : Set ι := ⋃ i ∈ T, S i
    have hU : Measurable[⨆ j ∈ U, mE.comap (X j)] fun ω ↦ ∏ i ∈ T, F i ω := by
      refine @Finset.measurable_fun_prod _ _ _ _ _ _ (_) _ T fun i hi ↦ ?_
      refine (hF i).mono (biSup_mono fun j hj ↦ ?_) le_rfl
      exact Set.mem_biUnion hi hj
    have hdU : Disjoint (S k) U := by
      refine Set.disjoint_iUnion₂_right.2 fun i hi ↦ ?_
      exact hd k (mem_insert_self _ _) i (mem_insert_of_mem hi) fun h ↦ hk (h ▸ hi)
    have h1 : IndepFun (F k) (fun ω ↦ ∏ i ∈ T, F i ω) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
        (indep_iSup_of_disjoint (fun i ↦ (hX i).comap_le) hind.iIndep hdU) (hF k).comap_le)
        hU.comap_le
    simp_rw [prod_insert hk]
    rw [h1.integral_fun_mul_eq_mul_integral ((hF k).mono (hle _) le_rfl).aestronglyMeasurable
      (hU.mono (hle _) le_rfl).aestronglyMeasurable, ih]

variable {N m : ℕ}

/-- The vertical couplings of a column `x` and the horizontal couplings to its right, as one
family of variables. -/
def column : Fin N ⊕ Fin N → (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ) → Fin m → ℝ
  | .inl x, J => J.1 x
  | .inr x, J => J.2 x

theorem measurable_column (i : Fin N ⊕ Fin N) :
    Measurable (column i : (Fin N → Fin m → ℝ) × (Fin N → Fin m → ℝ) → Fin m → ℝ) := by
  cases i with
  | inl x => exact (measurable_pi_apply x).comp measurable_fst
  | inr x => exact (measurable_pi_apply x).comp measurable_snd

theorem iIndepFun_column (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (ν : Fin N → Fin m → Measure ℝ) [∀ x y, IsProbabilityMeasure (ν x y)] :
    iIndepFun column (disorder μ ν) := by
  let law : Fin N ⊕ Fin N → Measure (Fin m → ℝ) := Sum.elim (fun _ ↦ μ) fun x ↦ Measure.pi (ν x)
  have hlaw (i : Fin N ⊕ Fin N) : IsProbabilityMeasure (law i) := by
    cases i <;> simp only [law, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h := measurePreserving_sumPiEquivProdPi_symm law
  have h1 : iIndepFun (fun i (x : Fin N ⊕ Fin N → Fin m → ℝ) ↦ x i) (Measure.pi law) :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (measurable_pi_apply i).aemeasurable).1 h1
  have hd : disorder μ ν = (Measure.pi fun i ↦ law (.inl i)).prod
    (Measure.pi fun i ↦ law (.inr i)) := rfl
  have hp : IsProbabilityMeasure (disorder μ ν) := by unfold disorder; infer_instance
  have he : (fun J i ↦ column i J) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ (Fin m → ℝ)).symm := by
    funext J i
    cases i <;> rfl
  have hm (i : Fin N ⊕ Fin N) : (disorder μ ν).map (column i) = law i := by
    have h3 : column i = (fun x : Fin N ⊕ Fin N → Fin m → ℝ ↦ x i) ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ (Fin m → ℝ)).symm := by
      rw [← he]
      rfl
    rw [h3, ← Measure.map_map (measurable_pi_apply i) (MeasurableEquiv.measurable _), hd,
      h.map_eq, (measurePreserving_eval law i).map_eq]
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_column i).aemeasurable, he, hd, h.map_eq,
    ← hd]
  simp_rw [hm]

end StatMech.StiffColumns
