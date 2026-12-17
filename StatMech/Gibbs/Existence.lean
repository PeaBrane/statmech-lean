module

public import StatMech.Finite.Gibbs
public import Mathlib.Data.Finset.Update
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Infinite-volume Gibbs measures for locally finite interactions

The DLR equations assert invariance under finite-volume resampling. We impose them on all
continuous real tests so each constraint is weakly closed. A finite collection of constraints is
solved by resampling its union at any boundary configuration. Compactness then gives a common law.
-/

@[expose] public section
noncomputable section
open Finset Function MeasureTheory
namespace StatMech

namespace Weight

variable {A X : Type*} [Fintype A] [MeasurableSpace X]

/-- The probability law of a finite experiment, pushed forward by an arbitrary observation. -/
def law (w : Weight A) (g : A → X) : ProbabilityMeasure X :=
  ⟨∑ a, ENNReal.ofReal (w.total⁻¹ * w.mass a) • Measure.dirac (g a), by
    constructor
    simp only [_root_.sum_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
      mul_nonneg (inv_nonneg.mpr w.total_pos.le) (w.nonneg a)), ← mul_sum,
      show (∑ a, w.mass a) = w.total from rfl, inv_mul_cancel₀ w.total_pos.ne',
      ENNReal.ofReal_one]⟩

theorem integral_law [MeasurableSingletonClass X] (w : Weight A) (g : A → X) (f : X → ℝ) :
    ∫ x, f x ∂(w.law g) = w.expect (f ∘ g) := by
  unfold law
  change ∫ x, f x ∂(∑ a, ENNReal.ofReal (w.total⁻¹ * w.mass a) • Measure.dirac (g a)) = _
  rw [integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, expect, smul_eq_mul, mul_sum, comp_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr w.total_pos.le) (w.nonneg a)),
    mul_assoc]

end Weight

namespace Gibbs

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The Feller property and nested consistency suffice for the compactness argument. -/
structure Resampling (ι X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  law : Finset ι → X → ProbabilityMeasure X
  feller : ∀ Λ (f : C(X, ℝ)), Continuous fun x ↦ ∫ y, f y ∂(law Λ x)
  consistent : ∀ {Λ Δ}, Λ ⊆ Δ → ∀ x (f : C(X, ℝ)),
    ∫ y, (∫ z, f z ∂(law Λ y)) ∂(law Δ x) = ∫ y, f y ∂(law Δ x)

namespace Resampling

variable (K : Resampling ι X)

/-- The laws solving the resampling equation for a single finite region. -/
def fixed (Λ : Finset ι) : Set (ProbabilityMeasure X) :=
  {μ | ∀ f : C(X, ℝ), ∫ x, (∫ y, f y ∂(K.law Λ x)) ∂μ = ∫ x, f x ∂μ}

variable [CompactSpace X] [BorelSpace X]

theorem isClosed_fixed (Λ : Finset ι) : IsClosed (K.fixed Λ) := by
  unfold fixed
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun f ↦ isClosed_eq ?_ ?_
  · exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, K.feller Λ f⟩ : C(X, ℝ))
  · exact ProbabilityMeasure.continuous_integral_continuousMap f

/-- Any consistent Feller resampling family on a nonempty compact Hausdorff space has a
simultaneously invariant probability law. No exhaustion or choice of subsequence is needed. -/
theorem exists_fixed [T2Space X] [Nonempty X] : ∃ μ, ∀ Λ, μ ∈ K.fixed Λ := by
  classical
  rw [← Set.nonempty_iInter]
  refine CompactSpace.iInter_nonempty K.isClosed_fixed fun s ↦ ?_
  refine ⟨K.law (s.biUnion id) (Classical.arbitrary X), Set.mem_iInter₂.mpr ?_⟩
  exact fun Λ hΛ ↦ K.consistent (subset_biUnion_of_mem id hΛ) _

end Resampling

/-- A locally finite interaction with arbitrary real scores on finite sets of spins.
At inverse temperature β each configuration receives a factor exp(β score) for each term. -/
structure Interaction (ι S E : Type*) where
  support : E → Finset ι
  incident : ι → Finset E
  mem_incident : ∀ i e, e ∈ incident i ↔ i ∈ support e
  score : ∀ e, (↥(support e) → S) → ℝ

namespace Interaction

variable {S E : Type*} [DecidableEq E] (H : Interaction ι S E) (β : ℝ)

/-- Sum over precisely the interaction terms meeting Λ, including crossing terms. -/
def localScore (Λ : Finset ι) (x : ι → S) : ℝ :=
  ∑ e ∈ Λ.biUnion H.incident, H.score e ((H.support e).restrict x)

variable [DecidableEq ι] [Fintype S] [Nonempty S]

/-- The law on spins inside Λ at fixed exterior x, before normalization. -/
def weights (Λ : Finset ι) (x : ι → S) : Weight (↥Λ → S) :=
  Weight.gibbs β fun a ↦ H.localScore Λ (updateFinset x Λ a)

/-- Conditional expectation by finite-volume resampling. -/
def resample (Λ : Finset ι) (f : (ι → S) → ℝ) (x : ι → S) : ℝ :=
  (H.weights β Λ x).expect (f ∘ updateFinset x Λ)

/-- The resampling law ignores the old contents of Λ. -/
theorem resample_update (Λ : Finset ι) (f : (ι → S) → ℝ) (x : ι → S) (a : ↥Λ → S) :
    H.resample β Λ f (updateFinset x Λ a) = H.resample β Λ f x := by
  have h : updateFinset (updateFinset x Λ a) Λ = updateFinset x Λ :=
    funext fun b ↦ updateFinset_updateFinset_of_subset Subset.rfl x a b
  unfold resample weights
  rw [h]

/-- Properness on exterior observables, without a regularity assumption on f. -/
theorem resample_exterior (Λ : Finset ι) (f : (ι → S) → ℝ)
    (hf : ∀ x y, (∀ i ∉ Λ, x i = y i) → f x = f y) (x : ι → S) :
    H.resample β Λ f x = f x := by
  have h : f ∘ updateFinset x Λ = fun _ ↦ f x := by
    funext a
    exact hf _ _ fun i hi ↦ by simp [updateFinset, hi]
  rw [resample, h, Weight.expect_const]

/-- Terms meeting Δ but missing Λ give a common factor for every assignment inside Λ. -/
private theorem factor {Λ Δ : Finset ι} (h : Λ ⊆ Δ) (x : ι → S) :
    ∃ c : ℝ, ∀ a : ↥Λ → S, Real.exp (β * H.localScore Δ (updateFinset x Λ a)) =
      c * (H.weights β Λ x).mass a := by
  let R := Δ.biUnion H.incident \ Λ.biUnion H.incident
  refine ⟨Real.exp (β * ∑ e ∈ R, H.score e ((H.support e).restrict x)), fun a ↦ ?_⟩
  have he (e : E) (he : e ∈ R) :
      (H.support e).restrict (updateFinset x Λ a) = (H.support e).restrict x := by
    funext i
    have hi : i.val ∉ Λ :=
      fun hi ↦ (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨_, hi, (H.mem_incident _ _).mpr i.prop⟩)
    exact dite_eq_right hi
  change _ = _ * Real.exp (β * H.localScore Λ (updateFinset x Λ a))
  rw [← Real.exp_add, ← mul_add]
  unfold localScore
  rw [← sum_sdiff (biUnion_subset_biUnion_of_subset_left H.incident h)]
  congr 3
  exact sum_congr rfl fun e hmem ↦ congrArg (H.score e) (he e hmem)

private theorem sum_resample {Λ Δ : Finset ι} (h : Λ ⊆ Δ) (f : (ι → S) → ℝ) (x : ι → S) :
    ∑ a : ↥Λ → S, Real.exp (β * H.localScore Δ (updateFinset x Λ a)) *
        H.resample β Λ f (updateFinset x Λ a) =
      ∑ a : ↥Λ → S, Real.exp (β * H.localScore Δ (updateFinset x Λ a)) *
        f (updateFinset x Λ a) := by
  obtain ⟨c, hc⟩ := H.factor β h x
  simp_rw [hc, H.resample_update β Λ f x, mul_assoc]
  rw [← mul_sum, ← mul_sum, ← sum_mul]
  let w := H.weights β Λ x
  change c * (w.total * w.expect (f ∘ updateFinset x Λ)) = _
  simp only [Weight.expect, smul_eq_mul, mul_inv_cancel_left₀ w.total_pos.ne', comp_apply]
  rfl

/-- Nested consistency follows by splitting a sample into Δ \ Λ and Λ, then summing
over the latter conditionally on the former. -/
theorem resample_resample {Λ Δ : Finset ι} (h : Λ ⊆ Δ) (f : (ι → S) → ℝ) (x : ι → S) :
    H.resample β Δ (H.resample β Λ f) x = H.resample β Δ f x := by
  have aux (D : Finset ι) (hd : Disjoint D Λ) :
      H.resample β (D ∪ Λ) (H.resample β Λ f) x = H.resample β (D ∪ Λ) f x := by
    let g := updateFinset x (D ∪ Λ)
    let w := H.weights β (D ∪ Λ) x
    change w.expect (H.resample β Λ f ∘ g) = w.expect (f ∘ g)
    rw [Weight.expect, Weight.expect]
    dsimp only [w, g]
    congr 1
    let e := Equiv.piFinsetUnion (fun _ : ι ↦ S) hd
    rw [← e.sum_comp, ← e.sum_comp (fun a ↦
      (H.weights β (D ∪ Λ) x).mass a • (f ∘ updateFinset x (D ∪ Λ)) a),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [e, weights, Weight.gibbs, comp_apply, smul_eq_mul,
      ← updateFinset_updateFinset hd]
    exact H.sum_resample β subset_union_right f (updateFinset x D b)
  simpa only [sdiff_union_of_subset h] using aux (Δ \ Λ) disjoint_sdiff.symm

variable [TopologicalSpace S] [DiscreteTopology S]

omit [DecidableEq ι] [Fintype S] [Nonempty S] in
theorem continuous_localScore (Λ : Finset ι) : Continuous (H.localScore Λ) := by
  refine continuous_finsetSum _ fun e _ ↦ ?_
  have h : Continuous (H.score e) := continuous_of_discreteTopology
  exact h.comp (show Continuous (fun x : ι → S ↦ (H.support e).restrict x) from
    continuous_pi fun i ↦ continuous_apply i.val)

/-- The finite-volume kernels take continuous observables to continuous observables. -/
theorem continuous_resample (Λ : Finset ι) {f : (ι → S) → ℝ} (hf : Continuous f) :
    Continuous (H.resample β Λ f) := by
  have hu (a : ↥Λ → S) : Continuous (fun x : ι → S ↦ updateFinset x Λ a) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ Λ
    · simp only [updateFinset, dite_eq_left hi]
      exact continuous_const
    · simp only [updateFinset, dite_eq_right hi]
      exact continuous_apply i
  have hm (a : ↥Λ → S) : Continuous (fun x ↦ (H.weights β Λ x).mass a) :=
    (continuous_const.mul ((H.continuous_localScore Λ).comp (hu a))).rexp
  have hz : Continuous (fun x ↦ (H.weights β Λ x).total) :=
    continuous_finsetSum _ fun a _ ↦ hm a
  exact (hz.inv₀ fun x ↦ (H.weights β Λ x).total_pos.ne').smul
    (continuous_finsetSum _ fun a _ ↦ (hm a).smul (hf.comp (hu a)))

variable [Countable ι] [MeasurableSpace S] [BorelSpace S]

/-- The full configuration after a finite Gibbs resampling, with exterior preserved. -/
def law (Λ : Finset ι) (x : ι → S) : ProbabilityMeasure (ι → S) :=
  (H.weights β Λ x).law (updateFinset x Λ)

theorem integral_law (Λ : Finset ι) (x : ι → S) (f : (ι → S) → ℝ) :
    ∫ y, f y ∂(H.law β Λ x) = H.resample β Λ f x :=
  Weight.integral_law _ _ f

/-- The consistent Feller family for a locally finite interaction. -/
def resampling : Resampling ι (ι → S) where
  law := H.law β
  feller Λ f := by
    simp_rw [integral_law]
    exact H.continuous_resample β Λ f.continuous
  consistent h x f := by
    simp_rw [integral_law]
    exact H.resample_resample β h f x

/-- The DLR equations on continuous tests for all finite volumes. -/
def IsDLR (μ : ProbabilityMeasure (ι → S)) : Prop :=
  ∀ Λ (f : C(ι → S, ℝ)), ∫ x, H.resample β Λ f x ∂μ = ∫ x, f x ∂μ

/-- A Gibbs state exists for every locally finite real interaction on a countable set of sites
with a nonempty finite discrete spin space and at every real inverse temperature. -/
theorem exists_dlr : ∃ μ : ProbabilityMeasure (ι → S), H.IsDLR β μ := by
  obtain ⟨μ, hμ⟩ := (H.resampling β).exists_fixed
  refine ⟨μ, fun Λ f ↦ ?_⟩
  have h : ∫ x, (∫ y, f y ∂(H.law β Λ x)) ∂μ = ∫ x, f x ∂μ := hμ Λ f
  simpa only [integral_law] using h

end Interaction
end Gibbs
end StatMech
