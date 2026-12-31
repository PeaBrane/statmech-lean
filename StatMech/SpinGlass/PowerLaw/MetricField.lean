module

public import StatMech.SpinGlass.PowerLaw.MetricWitness
public import StatMech.SpinGlass.PowerLaw.BondReplacement
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A Gaussian field over a random set of bonds

In Pei, *Power-law spin-glass order on positive-density sets without moment assumptions*,
the crossing lemma applies the finite-prior bound (4) conditionally on all randomness
except the released Gaussian field. The prior and the vector labels can both depend on
the mask. The only positivity input here is Chan, Hexagon 2612.04728v1, Theorem 3,
(11)–(12), for a deterministic prior and labels.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory Real
namespace StatMech.SpinGlass.PowerLaw.Metric

/-- Independent standard normals, one per coordinate. -/
abbrev chanGaussian (E : Type) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- The finite-prior linear positivity input (4). Both replicas use the same Gaussian
vector. The label map need not be injective. -/
def ChanInput : Prop :=
  ∀ {S E : Type} [Fintype S] [Fintype E] (w : Weight S) (L : S → E → ℝ),
    (∀ s, (∑ e, L s e ^ 2) ≤ 1) → ∀ v : ℝ, 0 < v →
      (∫ G, ReplicaVariance.pairMean (bondTilt w (fun s ↦ ∑ e, G e * L s e) v)
        (fun s t ↦ max 0 (-(∑ e, L s e * L t e))) ∂chanGaussian E) ≤ chanD v

/-- Residual randomness after splitting off the Gaussian field. The prior masses
may vanish individually and may depend on all the indicators. -/
structure MaskedField (A B : Type) [Fintype A] [Fintype B] (p z : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [probability : IsProbabilityMeasure P]
  mask : A × B → Ω → Bool
  measurable_mask : ∀ e, Measurable (mask e)
  independent : iIndepFun mask P
  mean : ∀ e, (∫ ω, CrossMask.bit (mask e ω) ∂P) = p
  prior : Ω → CrossMask.Spins A B → ℝ
  prior_nonneg : ∀ ω s, 0 ≤ prior ω s
  prior_pos : ∀ ω, ∃ s, 0 < prior ω s
  measurable_prior : ∀ s, Measurable fun ω ↦ prior ω s

attribute [instance] MaskedField.space MaskedField.probability

namespace MaskedField

variable {A B : Type} [Fintype A] [Fintype B] {p z : ℝ} (f : MaskedField A B p z)

/-- The released field is independent of the entire residual sample. -/
abbrev joint := f.P.prod (chanGaussian (A × B))

private theorem mask_independent :
    iIndepFun (fun e x ↦ f.mask e x.1) f.joint := by
  have map_fst {T : Type} [MeasurableSpace T] {g : f.Ω → T} (hg : Measurable g) :
      f.joint.map (fun x ↦ g x.1) = f.P.map g := by
    change f.joint.map (g ∘ Prod.fst) = _
    rw [← Measure.map_map hg measurable_fst, measurePreserving_fst.map_eq]
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun e ↦ ((f.measurable_mask e).comp measurable_fst).aemeasurable)).2 ?_
  have hm : Measurable (fun ω e ↦ f.mask e ω) := Measurable.of_eval f.measurable_mask
  refine (map_fst hm).trans ((f.independent.map_fun_eq_pi_map
    (fun e ↦ (f.measurable_mask e).aemeasurable)).trans ?_)
  exact congrArg Measure.pi (funext fun e ↦ (map_fst (f.measurable_mask e)).symm)

private theorem mask_mean (e : A × B) :
    (∫ x, CrossMask.bit (f.mask e x.1) ∂f.joint) = p := by
  rw [integral_fun_fst (fun ω ↦ CrossMask.bit (f.mask e ω)), f.mean]
  simp

section Weights
variable [DecidableEq A] [DecidableEq B]

/-- The conditional prior before adding the linear Gaussian exponent. -/
def base (ω : f.Ω) : Weight (CrossMask.Spins A B) where
  mass := f.prior ω
  nonneg := f.prior_nonneg ω
  pos := by
    obtain ⟨s, hs⟩ := f.prior_pos ω
    exact sum_pos' (fun t _ ↦ f.prior_nonneg ω t) ⟨s, mem_univ _, hs⟩

/-- Add the field with strength `exp z` on the masked labels. -/
def weight (x : f.Ω × (A × B → ℝ)) : Weight (CrossMask.Spins A B) :=
  bondTilt (f.base x.1)
    (fun s ↦ ∑ e, x.2 e * CrossMask.label (fun i ↦ f.mask i x.1) s e) (exp z)

theorem measurable_weight (s : CrossMask.Spins A B) :
    Measurable (fun x ↦ (f.weight x).prob s) := by
  have hm (t : CrossMask.Spins A B) : Measurable (fun x ↦ (f.weight x).mass t) := by
    change Measurable (fun x : f.Ω × (A × B → ℝ) ↦ f.prior x.1 t *
      exp (exp z * ∑ e, x.2 e * CrossMask.label (fun i ↦ f.mask i x.1) t e))
    refine ((f.measurable_prior t).comp measurable_fst).mul
      (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦ ?_)).exp
    exact ((measurable_pi_apply e).comp measurable_snd).mul
      ((measurable_of_finite (fun I ↦ CrossMask.label I t e)).comp
        (Measurable.of_eval fun i ↦ (f.measurable_mask i).comp measurable_fst))
  have ht : Measurable (fun x ↦ (f.weight x).total) :=
    Finset.measurable_sum _ fun t _ ↦ hm t
  exact ht.inv.mul (hm s)

private theorem integrable_covariance :
    Integrable (fun x ↦ ReplicaVariance.pairMean (f.weight x)
      (fun s t ↦ max 0 (-CrossMask.covariance (fun e ↦ f.mask e x.1) s t))) f.joint := by
  let F := fun (I : A × B → Bool) (s t : CrossMask.Spins A B) ↦
    max 0 (-CrossMask.covariance I s t)
  have hm : Measurable (fun x : f.Ω × (A × B → ℝ) ↦ fun e ↦ f.mask e x.1) :=
    Measurable.of_eval fun i ↦ (f.measurable_mask i).comp measurable_fst
  have hm' : Measurable (fun x ↦ ReplicaVariance.pairMean (f.weight x)
      (F (fun e ↦ f.mask e x.1))) := by
    simp only [ReplicaVariance.pairMean, Weight.expect_prob]
    exact Finset.measurable_sum _ fun s _ ↦ (f.measurable_weight s).mul
      (Finset.measurable_sum _ fun t _ ↦ (f.measurable_weight t).mul
        ((measurable_of_finite (fun I ↦ F I s t)).comp hm))
  let g := fun y : (A × B → Bool) × CrossMask.Spins A B × CrossMask.Spins A B ↦
    F y.1 y.2.1 y.2.2
  obtain ⟨C, hC⟩ := (Set.finite_range g).bddAbove
  refine Integrable.of_bound hm'.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  let I := fun e ↦ f.mask e x.1
  have hb (c : ℝ) : ReplicaVariance.pairMean (f.weight x) (fun _ _ ↦ c) = c := by
    simp [ReplicaVariance.pairMean]
  have hn : 0 ≤ ReplicaVariance.pairMean (f.weight x) (F I) :=
    (hb 0).ge.trans ((f.weight x).expect_mono fun s ↦
      (f.weight x).expect_mono fun t ↦ le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact le_trans ((f.weight x).expect_mono fun s ↦ (f.weight x).expect_mono fun t ↦
    hC (Set.mem_range_self (f := g) (I, s, t))) (hb C).le

/-- Apply the deterministic bound separately for each mask and residual prior. -/
theorem positivity [Nonempty A] [Nonempty B] (h : ChanInput) :
    (∫ x, ReplicaVariance.pairMean (f.weight x)
      (fun s t ↦ max 0 (-CrossMask.covariance (fun e ↦ f.mask e x.1) s t)) ∂f.joint) ≤
        chanD (exp z) := by
  rw [integral_prod _ f.integrable_covariance]
  refine le_trans (integral_mono f.integrable_covariance.integral_prod_left
    (integrable_const (chanD (exp z))) fun ω ↦ ?_) (by simp)
  exact h (f.base ω) (CrossMask.label fun e ↦ f.mask e ω)
    (CrossMask.label_sq_le_one _) (exp z) (exp_pos z)

end Weights

open scoped Classical in
/-- The replaced negative product test averaged over both sources of disorder. -/
def test : ℝ :=
  ∫ x, ReplicaVariance.pairMean (f.weight x)
    (fun s t ↦ max 0 (-CrossMask.productOverlap s t)) ∂f.joint

/-- Use any enumeration of the spin configurations for the replacement estimate. -/
theorem test_eq [iA : DecidableEq A] [iB : DecidableEq B] :
    f.test = ∫ x, ReplicaVariance.pairMean (f.weight x)
      (fun s t ↦ max 0 (-CrossMask.productOverlap s t)) ∂f.joint := by
  cases Subsingleton.elim (Classical.typeDecidableEq A) iA
  cases Subsingleton.elim (Classical.typeDecidableEq B) iB
  rfl

/-- The test is integrable without moment assumptions on the residual disorder. -/
theorem integrable_test [DecidableEq A] [DecidableEq B] :
    Integrable (fun x ↦ ReplicaVariance.pairMean (f.weight x)
      (fun s t ↦ max 0 (-CrossMask.productOverlap s t))) f.joint :=
  CrossMask.integrable_product_test (P := f.joint) f.weight f.measurable_weight

end MaskedField

/-- A local replacement bound for the product test and the finite-prior input
give all the crossing data, including the averaged masked positivity estimate. -/
theorem field_witness {V : Type} [Fintype V] [DecidableEq V] {μ : Law V}
    {A B : Finset V} {p z err : ℝ} (h : ChanInput) (hA : A.Nonempty) (hB : B.Nonempty)
    (f : MaskedField ↥A ↥B p z) (he : 0 ≤ err) (hr : neg μ A B ≤ f.test + err) :
    Nonempty (CrossWitness μ A B p z err) := by
  have : Nonempty ↥A := hA.coe_sort
  have : Nonempty ↥B := hB.coe_sort
  rw [f.test_eq] at hr
  exact ⟨{
    Ω := f.Ω × (↥A × ↥B → ℝ)
    P := f.joint
    mask := fun e x ↦ f.mask e x.1
    w := f.weight
    measurable_mask := fun e ↦ (f.measurable_mask e).comp measurable_fst
    independent := f.mask_independent
    mean := f.mask_mean
    measurable_weight := f.measurable_weight
    positivity := f.positivity h
    replacement := hr
    err_nonneg := he }⟩

end StatMech.SpinGlass.PowerLaw.Metric
