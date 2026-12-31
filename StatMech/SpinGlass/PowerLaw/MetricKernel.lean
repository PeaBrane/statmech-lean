module

public import StatMech.SpinGlass.PowerLaw.MetricData
public import StatMech.SpinGlass.ReplicaVariance

/-!
# Averaging two replicas in a common environment

The energy need only be measurable. Normalize at each environment and take
the product there before integrating. In particular, the construction allows
unbounded bonds with no first moment and a random prior with zero masses.
-/
@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace StatMech.SpinGlass.PowerLaw.Metric

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Ensemble (V : Type*) [Fintype V] [DecidableEq V] where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  prob : IsProbabilityMeasure P
  w : Ω → Weight (V → Bool)
  meas : ∀ σ, Measurable (fun ω ↦ (w ω).prob σ)

attribute [instance] Ensemble.space Ensemble.prob

namespace Ensemble
variable (e : Ensemble V)

def atom (s : Pair V) (ω : e.Ω) : ℝ :=
  (e.w ω).prob s.1 * (e.w ω).prob s.2

private theorem atoms (ω : e.Ω) : ∑ s, e.atom s ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [atom, ← mul_sum, Weight.sum_prob, mul_one]

private theorem atom_integrable (s : Pair V) : Integrable (e.atom s) e.P := by
  refine (integrable_const (μ := e.P) (1 : ℝ)).mono'
    ((e.meas s.1).mul (e.meas s.2)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  have h (x : Pair V) : 0 ≤ e.atom x ω :=
    mul_nonneg ((e.w ω).prob_nonneg _) ((e.w ω).prob_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (h s)]
  exact (single_le_sum (f := fun x ↦ e.atom x ω) (fun x _ ↦ h x) (mem_univ s)).trans
    (e.atoms ω).le

theorem normalize : ∑ s, (∫ ω, e.atom s ω ∂e.P) = 1 := by
  rw [← integral_finsetSum _ fun s _ ↦ e.atom_integrable s]
  simp [e.atoms]

def law : Law V where
  mass s := ∫ ω, e.atom s ω ∂e.P
  nonneg s := integral_nonneg fun ω ↦
    mul_nonneg ((e.w ω).prob_nonneg _) ((e.w ω).prob_nonneg _)
  pos := by rw [e.normalize]; norm_num

theorem expectation (F : Pair V → ℝ) :
    e.law.expect F = ∫ ω, ReplicaVariance.pairMean (e.w ω)
      (fun σ τ ↦ F (σ,τ)) ∂e.P := by
  have ht : e.law.total = 1 := e.normalize
  have h (ω : e.Ω) : ReplicaVariance.pairMean (e.w ω)
      (fun σ τ ↦ F (σ,τ)) = ∑ s, e.atom s ω * F s := by
    rw [Fintype.sum_prod_type]
    simp only [ReplicaVariance.pairMean, Weight.expect_prob, atom, mul_sum, mul_assoc]
  simp_rw [h]
  rw [integral_finsetSum _ (fun s _ ↦ (e.atom_integrable s).mul_const _),
    Weight.expect, ht, inv_one, one_smul]
  simp only [law, smul_eq_mul, integral_mul_const]

def square : ℝ :=
  ∫ ω, ReplicaVariance.pairMean (e.w ω) (fun σ τ ↦ siteOverlap σ τ ^ 2) ∂e.P

theorem square_eq : e.square = e.law.expect (fun s ↦ overlap univ s ^ 2) := by
  rw [e.expectation]
  simp only [square, overlap, mass, card_univ, siteOverlap]

theorem square_le [Nonempty V] : e.square ≤ 1 := by
  rw [e.square_eq]
  refine le_trans (e.law.expect_mono (g := fun _ ↦ (1 : ℝ)) ?_) (e.law.expect_const _).le
  intro s
  rw [show overlap univ s = siteOverlap s.1 s.2 by
    simp only [overlap, mass, card_univ, siteOverlap]]
  have h := ReplicaVariance.abs_siteOverlap_le_one s.1 s.2
  nlinarith [sq_abs (siteOverlap s.1 s.2), abs_nonneg (siteOverlap s.1 s.2)]

end Ensemble

/-- An arbitrary prior tilted by a finite energy. -/
def tilted (W : Weight (V → Bool)) (U : (V → Bool) → ℝ) : Weight (V → Bool) where
  mass σ := W.mass σ * Real.exp (U σ)
  nonneg σ := mul_nonneg (W.nonneg _) (Real.exp_pos _).le
  pos := by
    have hex : ∃ σ, 0 < W.mass σ := by
      by_contra! hn
      exact W.pos.not_ge (sum_nonpos (fun i _ ↦ hn i))
    obtain ⟨σ,hpos⟩ := hex
    exact sum_pos' (fun i _ ↦ mul_nonneg (W.nonneg i) (Real.exp_pos _).le)
      ⟨σ,mem_univ σ,mul_pos hpos (Real.exp_pos _)⟩

/-- A bond exponent. Each unordered edge is to be indexed once.
Independence and decay enter when proving the local estimates. -/
def gibbsEnsemble {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → Weight (V → Bool)) (hW : ∀ σ, Measurable fun ω ↦ (W ω).mass σ)
    {E : Type*} [Fintype E] (ends : E → V × V) (θ : E → ℝ)
    (X : E → Ω → ℝ) (hX : ∀ i, Measurable (X i)) : Ensemble V where
  Ω := Ω
  P := P
  prob := inferInstance
  w ω := tilted (W ω) fun σ ↦ ∑ i, θ i * X i ω *
    (Tilt.sign (σ (ends i).1) * Tilt.sign (σ (ends i).2))
  meas := by
    intro σ
    simp only [Weight.prob, Weight.total, tilted]
    fun_prop

end StatMech.SpinGlass.PowerLaw.Metric
