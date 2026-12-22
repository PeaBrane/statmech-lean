module

public import StatMech.Percolation.Excess.Poisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Response of the mean excess to the rates

In any finite network the derivative of the mean excess in the rate of an edge is the probability
that its ends are connected.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-- The formula for the mean excess, along a line of real rates. -/
def excessLine (a v : E → ℝ) (s : ℝ) : ℝ := ∑ e, (a e + s * v e) - Fintype.card V +
  bitMean (fun e ↦ a e + s * v e) fun ω ↦ (G.count (openBonds ω) : ℝ)

/-- The probability, along a line of real rates, that the ends of `e` are linked. -/
def linkLine (a v : E → ℝ) (e : E) (s : ℝ) : ℝ := bitMean (fun e ↦ a e + s * v e)
  fun ω ↦ if G.Linked (openBonds ω) (G.src e) (G.dst e) then 1 else 0

theorem hasDerivAt_excessLine (a v : E → ℝ) (s : ℝ) :
    HasDerivAt (excessLine G a v) (∑ e, v e * linkLine G a v e s) s := by
  have h₁ : HasDerivAt (fun s ↦ ∑ e, (a e + s * v e)) (∑ e, v e) s := by
    refine HasDerivAt.fun_sum fun e _ ↦ ?_
    simpa using ((hasDerivAt_id s).mul_const (v e)).const_add (a e)
  refine ((h₁.sub_const (Fintype.card V : ℝ)).add
    (hasDerivAt_bitMean a v (fun ω ↦ (G.count (openBonds ω) : ℝ)) s)).congr_deriv ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have h (g : (E → Bool) → ℝ) : 1 + bitMean (fun e ↦ a e + s * v e) g =
      bitMean (fun e ↦ a e + s * v e) fun ω ↦ 1 + g ω := by rw [bitMean_add, bitMean_const]
  rw [linkLine, ← mul_one_add, h]
  congr 2
  funext ω
  have h := G.count_insert (openBonds ω) e
  rw [openBonds_update, ← h]
  split_ifs <;> push_cast <;> ring

omit [Fintype V] in
theorem continuous_linkLine (a v : E → ℝ) (e : E) : Continuous (linkLine G a v e) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bitMean a v _ s).continuousAt

omit [Fintype V] in
theorem linkLine_eq (u v : E → ℝ≥0) (e : E) {s : ℝ} (hs : 0 ≤ s) :
    linkLine G (fun e ↦ u e) (fun e ↦ v e) e s =
      linkProb G (u + s.toNNReal • v) (G.src e) (G.dst e) := by
  rw [linkProb_eq, linkLine]
  congr 1
  funext e
  simp [Real.coe_toNNReal s hs]

theorem excessLine_zero (u v : E → ℝ≥0) :
    excessLine G (fun e ↦ u e) (fun e ↦ v e) 0 = meanExcess G u := by
  simp [excessLine, meanExcess_eq]

theorem excessLine_one (u v : E → ℝ≥0) :
    excessLine G (fun e ↦ u e) (fun e ↦ v e) 1 = meanExcess G (u + v) := by
  simp [excessLine, meanExcess_eq]

/-- Raising the rates from `u` to `u + v` raises the mean excess by the integral over `s` of `∑_e
v e P(the ends of e are linked)` at the rates `u + s v`. -/
theorem meanExcess_add_sub (u v : E → ℝ≥0) : meanExcess G (u + v) - meanExcess G u =
    ∫ s in (0 : ℝ)..1, ∑ e, (v e : ℝ) *
      linkProb G (u + s.toNNReal • v) (G.src e) (G.dst e) := by
  have hc : Continuous fun s ↦ ∑ e, (v e : ℝ) * linkLine G (fun e ↦ u e) (fun e ↦ v e) e s :=
    continuous_finsetSum _ fun e _ ↦ continuous_const.mul (continuous_linkLine G _ _ e)
  rw [← excessLine_one, ← excessLine_zero G u v,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_excessLine G (fun e ↦ u e) (fun e ↦ v e) s) (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s hs ↦ sum_congr rfl fun e _ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [linkLine_eq G u v e hs.1]

/-- Raising the rates raises the mean excess, by at most `∑_e v e P(the ends of e are linked)` at
the larger rates. -/
theorem meanExcess_add_sub_mem_Icc (u v : E → ℝ≥0) :
    meanExcess G (u + v) - meanExcess G u ∈
      Set.Icc 0 (∑ e, (v e : ℝ) * linkProb G (u + v) (G.src e) (G.dst e)) := by
  have hd := hasDerivAt_excessLine G (fun e ↦ (u e : ℝ)) (fun e ↦ (v e : ℝ))
  rw [← excessLine_one, ← excessLine_zero G u v]
  constructor
  · have := add_le_of_hasDerivAt (c := 0) hd fun s hs ↦ sum_nonneg fun e _ ↦
      mul_nonneg (v e).2 (linkLine_eq G u v e hs.1 ▸ (linkProb_mem_Icc G _ _ _).1)
    linarith
  · have := add_le_of_hasDerivAt (c := -∑ e, (v e : ℝ) * linkProb G (u + v) (G.src e) (G.dst e))
      (fun s ↦ (hd s).neg) fun s hs ↦ by
        refine neg_le_neg (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (v e).2)
        rw [linkLine_eq G u v e hs.1]
        refine linkProb_mono G (fun e ↦ add_le_add le_rfl ?_) _ _
        exact mul_le_of_le_one_left' (Real.toNNReal_le_one.mpr hs.2)
    simp only [Pi.neg_apply] at this
    linarith

end StatMech.Excess
