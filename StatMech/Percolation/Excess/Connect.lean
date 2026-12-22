module

public import StatMech.Percolation.Excess.Line
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The density as an integral of connection probabilities on the line

The finite formula for the response of the excess divided by the length of the interval converges to
`∫ ∑_d D d P(0 ↔ d)`, with connection probabilities on the whole line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt Adj adj_symm)
namespace StatMech.Excess

variable {K H D : ℕ → ℝ≥0}

/-- In a box of radius `R`, the center is linked to the point at distance `d` on its right. -/
def Reaches (R d : ℕ) (ω : IntervalEdge (2 * R + 1) → Bool) : Prop :=
  ∃ i : Fin (2 * R + 1), (i : ℕ) = R + d ∧
    (interval (2 * R + 1)).Linked (openBonds ω) (center R) i

/-- The probability of `Reaches R d`. -/
def boxLink (K : ℕ → ℝ≥0) (R d : ℕ) : ℝ :=
  bitMean (fun e ↦ rate K (2 * R + 1) e) fun ω ↦ if Reaches R d ω then 1 else 0

theorem boxLink_nonneg (R d : ℕ) : 0 ≤ boxLink K R d :=
  bitMean_nonneg (fun _ ↦ NNReal.coe_nonneg _) fun _ ↦ by split_ifs <;> norm_num

theorem boxLink_le_one (R d : ℕ) : boxLink K R d ≤ 1 := by
  rw [← bitMean_const (fun e ↦ (rate K (2 * R + 1) e : ℝ)) 1]
  exact bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun _ ↦ by split_ifs <;> norm_num

theorem lineLinkProb_mem_Icc (K : ℕ → ℝ≥0) (d : ℕ) : lineLinkProb K d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `P_K(0 ↔ d)` on the line is the limit over boxes. -/
theorem tendsto_boxLink (K : ℕ → ℝ≥0) (d : ℕ) :
    Tendsto (fun R ↦ boxLink K R d) atTop (𝓝 (lineLinkProb K d)) := by
  have hm : Monotone fun R ↦ {ω : Config 1 | Reaches R d (seeBox R ω)} := by
    rintro R R' h ω ⟨i, hi, hl⟩
    have h' : R' - R + (2 * R + 1) ≤ 2 * R' + 1 := by omega
    have hc : shift (R' - R) h' (center R) = center R' := Fin.ext (Nat.add_sub_cancel' h)
    rw [← pull_seeBox h h'] at hl
    have hl := linked_pull hl
    rw [hc] at hl
    exact ⟨_, by simp only [shift]; omega, hl⟩
  have hU : {ω : Config 1 | Connected ω 0 fun _ ↦ (d : ℤ)} =
      ⋃ R, {ω | Reaches R d (seeBox R ω)} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := linked_of_connected h
      obtain ⟨i, hi, hl⟩ := hR R le_rfl
      exact ⟨R, i, by omega, hl⟩
    · rintro ⟨R, i, hi, hl⟩
      have h := connected_of_linked_center hl
      rwa [show (-R : ℤ) + (i : ℕ) = d by omega] at h
  rw [lineLinkProb, hU]
  exact tendsto_box_union K (fun R ↦ Reaches R d) hm

/-- Links inside an interval are connections on the line. -/
theorem linkProb_le_line (K : ℕ → ℝ≥0) (N : ℕ) (e : IntervalEdge N) :
    linkProb (interval N) (rate K N) e.1.1 e.1.2 ≤ lineLinkProb K (separation e) := by
  rw [linkProb_eq, ← lineLaw_see K (-(e.1.1 : ℕ)) N fun ω ↦
    (interval N).Linked (openBonds ω) e.1.1 e.1.2]
  refine measureReal_mono fun ω hω ↦ ?_
  have h := connected_of_linked hω
  have h₀ : (e.1.1 : ℕ) < e.1.2 := e.2
  rwa [neg_add_cancel, show -((e.1.1 : ℕ) : ℤ) + ((e.1.2 : ℕ) : ℤ) = (separation e : ℕ) by
    unfold separation; omega] at h

/-- Two points at distance at least `R` from the ends are linked at least as in a box of radius
`R`. -/
theorem boxLink_le_linkProb (K : ℕ → ℝ≥0) {R N : ℕ} (e : IntervalEdge N) (h₁ : R ≤ e.1.1)
    (h₂ : (e.1.1 : ℕ) + R < N) :
    boxLink K R (separation e) ≤ linkProb (interval N) (rate K N) e.1.1 e.1.2 := by
  have h : (e.1.1 : ℕ) - R + (2 * R + 1) ≤ N := by omega
  have hc : shift ((e.1.1 : ℕ) - R) h (center R) = e.1.1 := Fin.ext (Nat.add_sub_cancel' h₁)
  rw [linkProb_eq, boxLink, ← bitMean_pull K _ h fun ω ↦
    if Reaches R (separation e) ω then 1 else 0]
  refine bitMean_le (fun _ ↦ NNReal.coe_nonneg _) fun ω ↦ ?_
  split_ifs with hr hl
  · exact le_rfl
  · obtain ⟨i, hi, hr⟩ := hr
    have hr := linked_pull hr
    have h₀ : (e.1.1 : ℕ) < e.1.2 := e.2
    have hi' : shift ((e.1.1 : ℕ) - R) h i = e.1.2 := Fin.ext (by
      simp only [shift, hi, separation]
      omega)
    rw [hc, hi'] at hr
    exact (hl hr).elim
  · exact zero_le_one
  · exact le_rfl

theorem summable_mul_of_le_one (hD : Summable D) {f : ℕ → ℝ} (h₀ : ∀ d, 0 ≤ f d)
    (h₁ : ∀ d, f d ≤ 1) : Summable fun d ↦ (D (d + 1) : ℝ) * f (d + 1) :=
  (summable_shift hD).of_nonneg_of_le (fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (h₀ _))
    fun _ ↦ mul_le_of_le_one_right (NNReal.coe_nonneg _) (h₁ _)

/-- The average over an interval of `∑_l D (l - i) P(i ↔ l)`, with links inside the interval. -/
def linkAverage (K D : ℕ → ℝ≥0) (N : ℕ) : ℝ :=
  (∑ e : IntervalEdge N, (rate D N e : ℝ) *
    linkProb (interval N) (rate K N) e.1.1 e.1.2) / N

theorem linkAverage_le (K D : ℕ → ℝ≥0) (N : ℕ) :
    linkAverage K D N ≤ (∑ e : IntervalEdge N, (D (separation e) : ℝ) *
      lineLinkProb K (separation e)) / N :=
  div_le_div_of_nonneg_right (sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (linkProb_le_line K N e) (NNReal.coe_nonneg _)) N.cast_nonneg

/-- The averages converge to the sum with connection probabilities on the line. -/
theorem tendsto_linkAverage (K : ℕ → ℝ≥0) (hD : Summable D) :
    Tendsto (linkAverage K D) atTop
      (𝓝 (∑' d, (D (d + 1) : ℝ) * lineLinkProb K (d + 1))) := by
  have hup := tendsto_sum_separation_div (f := fun d ↦ (D d : ℝ) * lineLinkProb K d)
    (summable_mul_of_le_one hD (fun d ↦ (lineLinkProb_mem_Icc K d).1)
      fun d ↦ (lineLinkProb_mem_Icc K d).2)
  -- Lower bounds from boxes of a fixed radius.
  let S : ℕ → ℕ → ℝ := fun R n ↦
    ∑ e : IntervalEdge n, (D (separation e) : ℝ) * boxLink K R (separation e)
  have hlow (R : ℕ) : Tendsto (fun N ↦ S R (N - 2 * R) / N) atTop
      (𝓝 (∑' d, (D (d + 1) : ℝ) * boxLink K R (d + 1))) := by
    have h := ((tendsto_sum_separation_div (f := fun d ↦ (D d : ℝ) * boxLink K R d)
      (summable_mul_of_le_one hD (boxLink_nonneg R) (boxLink_le_one R))).div
        (tendsto_ratio (2 * R)) one_ne_zero)
    rw [div_one] at h
    refine (tendsto_add_atTop_iff_nat (2 * R)).mp (h.congr' (eventually_atTop.mpr
      ⟨1, fun n hn ↦ ?_⟩))
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change S R n / n / (((n + 2 * R : ℕ) : ℝ) / n) =
      S R (n + 2 * R - 2 * R) / ((n + 2 * R : ℕ) : ℝ)
    rw [Nat.add_sub_cancel, div_div_div_cancel_right₀ this]
  have hlow' (R N : ℕ) (hN : 2 * R ≤ N) : S R (N - 2 * R) / N ≤ linkAverage K D N := by
    have hR : R + (N - 2 * R) ≤ N := by omega
    refine div_le_div_of_nonneg_right (le_trans (sum_le_sum fun e _ ↦ ?_) (sum_shiftEdge_le R hR
      fun e ↦ mul_nonneg (NNReal.coe_nonneg _) (linkProb_mem_Icc _ _ _ _).1)) N.cast_nonneg
    have h := boxLink_le_linkProb K (R := R) (shiftEdge R hR e) (Nat.le_add_left _ _) (by
      have := e.1.1.2
      simp only [shiftEdge, shift]
      omega)
    rw [separation_shiftEdge] at h
    rw [rate, separation_shiftEdge]
    exact mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg _)
  -- The lower bounds converge to the upper bound.
  have hsup : Tendsto (fun R ↦ ∑' d, (D (d + 1) : ℝ) * boxLink K R (d + 1)) atTop
      (𝓝 (∑' d, (D (d + 1) : ℝ) * lineLinkProb K (d + 1))) :=
    tendsto_tsum_of_dominated_convergence (summable_shift hD)
      (fun d ↦ (tendsto_boxLink K (d + 1)).const_mul _) (.of_forall fun R d ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (boxLink_nonneg _ _))]
        exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (boxLink_le_one _ _))
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨R, hR⟩ := (hsup.eventually_const_lt ha).exists
    filter_upwards [(hlow R).eventually_const_lt hR, eventually_ge_atTop (2 * R)] with N h₁ h₂
    exact h₁.trans_le (hlow' R N h₂)
  · filter_upwards [hup.eventually_lt_const ha] with N h
    exact (linkAverage_le K D N).trans_lt h

theorem linkAverage_mem_Icc (hD : Summable D) (N : ℕ) :
    linkAverage K D N ∈ Set.Icc 0 (∑' d, (D (d + 1) : ℝ)) := by
  refine ⟨div_nonneg (sum_nonneg fun e _ ↦ mul_nonneg (NNReal.coe_nonneg _)
    (linkProb_mem_Icc _ _ _ _).1) N.cast_nonneg, ?_⟩
  refine div_le_of_le_mul₀ N.cast_nonneg (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _) ?_
  refine (sum_le_sum fun e _ ↦ mul_le_of_le_one_right (NNReal.coe_nonneg _)
    (linkProb_mem_Icc _ _ _ _).2).trans ?_
  refine (sum_separation (fun d ↦ (D d : ℝ)) N).trans_le ?_
  refine (sum_le_card_nsmul _ _ _ fun l _ ↦ reach_le hD l).trans_eq ?_
  rw [card_range, nsmul_eq_mul, mul_comm]

end StatMech.Excess
