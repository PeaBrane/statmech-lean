module

public import StatMech.SpinGlass.PowerLaw.CrossMask
public import StatMech.SpinGlass.PowerLaw.MetricData

/-!
# From local masked spin laws to the crossing estimate

The comparison on a random set of bonds in Pei, *Power-law spin-glass order on
positive-density sets without moment assumptions*, uses the linear positivity bound
of Chan, Hexagon 2612.04728v1, Theorem 3, (11)–(12). We take that bound on masked
covariances and the cost of replacing the original observable as explicit inputs.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace StatMech.SpinGlass.PowerLaw.Metric

/-- Chan's bound at field strength `v`. -/
def chanD (v : ℝ) : ℝ :=
  if log v < 32 then 1 else min 1 ((8 * log (log v) + 17) / log v)

/-- A common bound for both branches on the logarithmic scale. -/
theorem chanD_exp_le {z : ℝ} (hz : 1 ≤ z) : chanD (exp z) ≤ 40 * (√z)⁻¹ := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hs : 1 ≤ √z := one_le_sqrt.mpr hz
  have hs' : 0 < √z := zero_lt_one.trans_le hs
  rw [chanD, log_exp, ← div_eq_mul_inv]
  split_ifs with h
  · rw [le_div_iff₀ hs', one_mul]
    exact sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  refine (min_le_right _ _).trans ?_
  have hlog : log z ≤ 2 * √z := by
    have h' := log_le_self (sqrt_nonneg z)
    rw [log_sqrt hz'.le] at h'
    linarith
  have hn : 8 * log z + 17 ≤ 40 * √z := by linarith
  rw [div_le_div_iff₀ hz' hs']
  simpa only [mul_assoc, mul_self_sqrt hz'.le] using mul_le_mul_of_nonneg_right hn hs'.le

/-- Local replacement data for two blocks. The two replicas are drawn independently
from the same weight at fixed disorder. The weight may depend on the full mask. -/
structure CrossWitness {V : Type*} [Fintype V] [DecidableEq V]
    (μ : Law V) (A B : Finset V) (p z err : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [probability : IsProbabilityMeasure P]
  mask : ↥A × ↥B → Ω → Bool
  w : Ω → Weight (CrossMask.Spins ↥A ↥B)
  measurable_mask : ∀ e, Measurable (mask e)
  independent : iIndepFun mask P
  mean : ∀ e, (∫ ω, CrossMask.bit (mask e ω) ∂P) = p
  measurable_weight : ∀ s, Measurable fun ω ↦ (w ω).prob s
  positivity : (∫ ω, ReplicaVariance.pairMean (w ω)
    (fun s t ↦ max 0 (-CrossMask.covariance (fun e ↦ mask e ω) s t)) ∂P) ≤ chanD (exp z)
  replacement : neg μ A B ≤ (∫ ω, ReplicaVariance.pairMean (w ω)
    (fun s t ↦ max 0 (-CrossMask.productOverlap s t)) ∂P) + err
  err_nonneg : 0 ≤ err

private theorem crossing_cost_le {m n p z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hp : 0 < p) (hz : 1 ≤ z) :
    (chanD (exp z) + 3 * √(1 / m + 1 / n)) / p ≤
      40 / p * ((√z)⁻¹ + (√m)⁻¹ + (√n)⁻¹) := by
  have hs : √(1 / m + 1 / n) ≤ (√m)⁻¹ + (√n)⁻¹ := by
    rw [one_div, one_div, ← sqrt_inv, ← sqrt_inv, sqrt_le_left (by positivity),
      add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  have hsum : 0 ≤ (√m)⁻¹ + (√n)⁻¹ := by positivity
  linarith only [chanD_exp_le hz, hs, hsum]

/-- The replacement cost applies to the original product test and stays outside
the amplification by the reciprocal selection probability. -/
theorem witness_crossing {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Law V} {A B : Finset V} {p z err : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < p) (hz : 1 ≤ z) (h : CrossWitness μ A B p z err) :
    neg μ A B ≤ (40 / p) * ((√z)⁻¹ + (√(mass A))⁻¹ + (√(mass B))⁻¹) + err := by
  have : Nonempty ↥A := hA.coe_sort
  have : Nonempty ↥B := hB.coe_sort
  let : MeasurableSpace h.Ω := h.space
  have : IsProbabilityMeasure h.P := h.probability
  -- Compare the replaced law with itself, then transfer the test to μ just once.
  have hb := (CrossMask.crossing (P := h.P) (err := 0) h.mask h.measurable_mask h.w hp
    h.independent h.mean h.measurable_weight h.positivity h.P h.w h.measurable_weight
    (by rw [add_zero])).2
  rw [add_zero, Fintype.card_coe, Fintype.card_coe] at hb
  refine h.replacement.trans (add_le_add_left (hb.trans ?_) _)
  exact crossing_cost_le (by positivity) (by positivity) hp hz

end StatMech.SpinGlass.PowerLaw.Metric
