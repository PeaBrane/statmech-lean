module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# McDiarmid's inequality

Let `x i`, for `i` in a finite set, be independent random variables with values in arbitrary
measurable spaces, and let `f` be a real function of all of them that changes by at most `c i` if
`x i` is changed. Then `f` exceeds its mean by `t` with probability at most
`exp (-2 t² / ∑ i, (c i)²)`.

The proof is by induction on the number of variables. The mean of `f` over the first variable is a
function of the other ones with the same property. For given values of the other variables `f` lies
in an interval of length `c 0`, and Hoeffding's lemma bounds its exponential moments.

* `hasSubgaussianMGF_of_bounded_differences`: the bound for the exponential moments.
* `real_mean_add_le_of_bounded_differences`: the inequality.

C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989,
<https://doi.org/10.1017/CBO9781107359949.008>.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function Classical
open scoped NNReal
namespace StatMech
namespace BoundedDifferences

/-- One more independent variable, on which the function depends only weakly. -/
theorem hasSubgaussianMGF_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × Ω' → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) {a b : ℝ≥0}
    (ha : ∀ x x' y, |f (x, y) - f (x', y)| ≤ 2 * a)
    (hb : HasSubgaussianMGF (fun y ↦ ∫ x, f (x, y) ∂μ - ∫ z, f z ∂μ.prod ν) b ν) :
    HasSubgaussianMGF (fun z ↦ f z - ∫ z, f z ∂μ.prod ν) (a ^ 2 + b) (μ.prod ν) := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  set E := ∫ z, f z ∂μ.prod ν with hE
  have hint (t : ℝ) : Integrable (fun z ↦ Real.exp (t * (f z - E))) (μ.prod ν) := by
    refine .of_bound (by fun_prop) (Real.exp (|t| * (B + |E|))) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hB z])) (abs_nonneg t)
  refine ⟨hint, fun t ↦ ?_⟩
  have hy (y : Ω') : mgf (fun x ↦ f (x, y) - ∫ x, f (x, y) ∂μ) μ t ≤
      Real.exp (a ^ 2 * t ^ 2 / 2) := by
    have hbdd : BddBelow (Set.range fun x ↦ f (x, y)) :=
      ⟨-B, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hB _)).1⟩
    have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun x ↦ f (x, y))
      (a := ⨅ x, f (x, y)) (b := (⨅ x, f (x, y)) + 2 * a) (by fun_prop) (.of_forall fun x ↦
        ⟨ciInf_le hbdd x, by
          rw [← sub_le_iff_le_add]
          exact le_ciInf fun x' ↦ by linarith [(abs_le.mp (ha x x' y)).2]⟩)).mgf_le t
    refine h.trans_eq ?_
    congr 3
    rw [add_sub_cancel_left]
    push_cast
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  calc mgf (fun z ↦ f z - E) (μ.prod ν) t
      = ∫ y, ∫ x, Real.exp (t * (f (x, y) - E)) ∂μ ∂ν := integral_prod_symm _ (hint t)
    _ = ∫ y, Real.exp (t * (∫ x, f (x, y) ∂μ - E)) *
          mgf (fun x ↦ f (x, y) - ∫ x, f (x, y) ∂μ) μ t ∂ν := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [mgf]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only
        rw [← Real.exp_add]
        ring_nf
    _ ≤ ∫ y, Real.exp (t * (∫ x, f (x, y) ∂μ - E)) * Real.exp (a ^ 2 * t ^ 2 / 2) ∂ν := by
        refine integral_mono_of_nonneg
          (.of_forall fun y ↦ mul_nonneg (Real.exp_pos _).le mgf_nonneg)
          ((hb.integrable_exp_mul t).mul_const _) (.of_forall fun y ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hy y) (Real.exp_pos _).le
    _ = Real.exp (a ^ 2 * t ^ 2 / 2) * mgf (fun y ↦ ∫ x, f (x, y) ∂μ - E) ν t := by
        rw [integral_mul_const, mul_comm]
        rfl
    _ ≤ Real.exp (a ^ 2 * t ^ 2 / 2) * Real.exp (b * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hb.mgf_le t) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]
        push_cast
        ring_nf

theorem hasSubgaussianMGF_fin : ∀ (n : ℕ) {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, X i) → ℝ}
    (_ : Measurable f) {B : ℝ} (_ : ∀ x, |f x| ≤ B) {a : Fin n → ℝ≥0}
    (_ : ∀ i x y, |f (update x i y) - f x| ≤ 2 * a i),
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ) (∑ i, a i ^ 2) (Measure.pi μ)
  | 0, X, _, μ, _, f, hf, B, hB, a, ha => by
    have h (x : ∀ i, X i) : f x - ∫ y, f y ∂Measure.pi μ = 0 := by
      have h₀ : ∀ y, f y = f x := fun y ↦ congrArg f (Subsingleton.elim _ _)
      simp [h₀]
    simp only [h, Finset.univ_eq_empty, Finset.sum_empty]
    exact .fun_zero
  | n + 1, X, _, μ, _, f, hf, B, hB, a, ha => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have he : MeasurePreserving e (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j))) :=
      measurePreserving_piFinSuccAbove μ 0
    let F := fun z ↦ f (e.symm z)
    have hF : Measurable F := hf.comp e.symm.measurable
    have he₀ (x : X 0) (y : ∀ j, X (Fin.succAbove 0 j)) : e.symm (x, y) 0 = x :=
      congrArg Prod.fst (e.apply_symm_apply (x, y))
    have he₁ (x : X 0) (y : ∀ j, X (Fin.succAbove 0 j)) (j) :
        e.symm (x, y) (Fin.succAbove 0 j) = y j :=
      congrFun (congrArg Prod.snd (e.apply_symm_apply (x, y))) j
    have hup₀ (x x' : X 0) (y : ∀ j, X (Fin.succAbove 0 j)) :
        e.symm (x, y) = update (e.symm (x', y)) 0 x := by
      funext i
      refine Fin.succAboveCases 0 ?_ (fun j ↦ ?_) i
      · rw [update_self, he₀]
      · rw [update_of_ne (Fin.succAbove_ne 0 j), he₁, he₁]
    have hup (x : X 0) (y : ∀ j, X (Fin.succAbove 0 j)) (j) (b) :
        e.symm (x, update y j b) = update (e.symm (x, y)) (Fin.succAbove 0 j) b := by
      funext i
      refine Fin.succAboveCases 0 ?_ (fun k ↦ ?_) i
      · rw [update_of_ne (Fin.succAbove_ne 0 j).symm, he₀, he₀]
      · rw [he₁]
        by_cases hk : k = j
        · subst hk
          rw [update_self, update_self]
        · rw [update_of_ne hk, update_of_ne fun h ↦ hk (Fin.succAbove_right_injective h), he₁]
    have hFi (y) : Integrable (fun x ↦ F (x, y)) (μ 0) :=
      .of_bound (hF.comp measurable_prodMk_right).aestronglyMeasurable B (.of_forall fun x ↦ hB _)
    have ih := hasSubgaussianMGF_fin n (fun j ↦ μ (Fin.succAbove 0 j))
      (f := fun y ↦ ∫ x, F (x, y) ∂μ 0) (hF.stronglyMeasurable.integral_prod_left').measurable
      (B := B) (fun y ↦ by
        have := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun x ↦ F (x, y)) (C := B)
          (.of_forall fun x ↦ hB _)
        simpa using this) (a := fun j ↦ a (Fin.succAbove 0 j)) (fun j y b ↦ by
        rw [← integral_sub (hFi _) (hFi _)]
        have := norm_integral_le_of_norm_le_const (μ := μ 0)
          (f := fun x ↦ F (x, update y j b) - F (x, y)) (C := 2 * a (Fin.succAbove 0 j))
          (.of_forall fun x ↦ by
            simp only [F, hup]
            exact ha _ _ _)
        simpa using this)
    have hmean : ∫ y, ∫ x, F (x, y) ∂μ 0 ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)) =
        ∫ z, F z ∂(μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) :=
      (integral_prod_symm _ (.of_bound hF.aestronglyMeasurable B (.of_forall fun x ↦ hB _))).symm
    rw [hmean] at ih
    have h := hasSubgaussianMGF_prod (μ 0) (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) hF
      (fun z ↦ hB _) (a := a 0) (fun x x' y ↦ by
        simp only [F]
        rw [hup₀ x x' y]
        exact ha _ _ _) ih
    rw [← he.map_eq] at h
    have h' := h.of_map e.measurable.aemeasurable
    rw [Fin.sum_univ_succAbove _ 0]
    convert h' using 2 with x
    simp only [F, comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [he.map_eq, ← he.integral_comp' (g := fun z ↦ f (e.symm z))]
    exact congrArg (f x - ·) (integral_congr_ae (.of_forall fun x ↦
      congrArg f (e.symm_apply_apply x).symm))

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- A function with bounded differences is bounded. -/
theorem abs_sub_le_sum {f : (∀ i, X i) → ℝ} {c : ι → ℝ}
    (hc : ∀ i x y, |f (update x i y) - f x| ≤ c i) (x y : ∀ i, X i) :
    |f x - f y| ≤ ∑ i, c i := by
  suffices h : ∀ s : Finset ι, |f (s.piecewise x y) - f y| ≤ ∑ i ∈ s, c i by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.piecewise_insert, Finset.sum_insert hi]
    have := abs_sub_le (f (update (s.piecewise x y) i (x i))) (f (s.piecewise x y)) (f y)
    linarith [hc i (s.piecewise x y) (x i)]

end BoundedDifferences
open BoundedDifferences

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The exponential moments of a function with bounded differences. -/
theorem hasSubgaussianMGF_of_bounded_differences (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) {a : ι → ℝ≥0}
    (ha : ∀ i x y, |f (update x i y) - f x| ≤ 2 * a i) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ) (∑ i, a i ^ 2) (Measure.pi μ) := by
  let e := (Fintype.equivFin ι).symm
  let T := MeasurableEquiv.piCongrLeft X e
  have hT : MeasurePreserving T (Measure.pi fun j ↦ μ (e j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hx : Nonempty (∀ i, X i) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  obtain ⟨x₀⟩ := hx
  have hup (x : ∀ j, X (e j)) (j) (b) : T (update x j b) = update (T x) (e j) b := by
    funext i
    obtain ⟨k, rfl⟩ := e.surjective i
    refine (Equiv.piCongrLeft_apply_apply X e _ k).trans ?_
    by_cases hk : k = j
    · subst hk
      rw [update_self, update_self]
    · rw [update_of_ne hk, update_of_ne fun h ↦ hk (e.injective h)]
      exact (Equiv.piCongrLeft_apply_apply X e x k).symm
  have h := hasSubgaussianMGF_fin _ (fun j ↦ μ (e j)) (f := fun x ↦ f (T x)) (hf.comp T.measurable)
    (B := |f x₀| + ∑ i, 2 * (a i : ℝ)) (fun x ↦ by
      have h₁ := abs_sub_le_sum ha (T x) x₀
      have h₂ := abs_sub_abs_le_abs_sub (f (T x)) (f x₀)
      linarith) (a := fun j ↦ a (e j)) (fun j x b ↦ by
      simp only [hup]
      exact ha _ _ _)
  have hmean : ∫ x, f (T x) ∂Measure.pi (fun j ↦ μ (e j)) = ∫ y, f y ∂Measure.pi μ :=
    hT.integral_comp' f
  rw [hmean, e.sum_comp fun i ↦ a i ^ 2] at h
  constructor
  · intro t
    exact (hT.integrable_comp_emb T.measurableEmbedding).mp (h.integrable_exp_mul t)
  · intro t
    refine le_trans (le_of_eq ?_) (h.mgf_le t)
    exact (hT.integral_comp' fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ))).symm

/-- **McDiarmid's inequality.** If a change of the coordinate `i` changes `f` by at most `c i`, then
`f` exceeds its mean under a product measure by `t` with probability at most
`exp (-2 t² / ∑ i, (c i)²)`. -/
theorem real_mean_add_le_of_bounded_differences {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hc : ∀ i x y, |f (Function.update x i y) - f x| ≤ c i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} ≤
      Real.exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hx : Nonempty (∀ i, X i) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  obtain ⟨x₀⟩ := hx
  have hc₀ (i) : 0 ≤ c i := (abs_nonneg _).trans (hc i x₀ (x₀ i))
  have h := (hasSubgaussianMGF_of_bounded_differences μ hf
    (a := fun i ↦ ⟨c i / 2, by linarith [hc₀ i]⟩) fun i x y ↦ (hc i x y).trans_eq (by
      change c i = 2 * (c i / 2)
      ring)).measure_ge_le ht
  have hset : {x | ∫ y, f y ∂Measure.pi μ + t ≤ f x} =
      {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine h.trans_eq (congrArg Real.exp ?_)
  push_cast
  have hs : ∑ i, (c i / 2) ^ 2 = (∑ i, c i ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change -t ^ 2 / (2 * ∑ i, (c i / 2) ^ 2) = _
  rw [hs]
  rcases eq_or_ne (∑ i, c i ^ 2) 0 with h₀ | h₀
  · simp [h₀]
  · field_simp
    ring

end StatMech
