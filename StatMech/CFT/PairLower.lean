module

public import StatMech.CFT.PairLower.Transfer
public import StatMech.Potts.PairLower

/-!
# A nonzero reflected witness from successful FK explorations

The single-orientation route discards the joined-only witness as a relative
four-arm error. The sum over orientations counts it in the disconnected
remainder instead. The latter route needs no comparison with four arms.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox.ArmInput
open NeutralPair

variable (A : ArmInput) (B : PairScale)

private theorem outer_nonneg (k : ℕ) : 0 ≤ A.outer B k :=
  mul_nonneg B.attachment_pos.le (sq_nonneg _)

private theorem boost_nonneg (r : ℝ) (k : ℕ) (h : 0 ≤ B.Δ r k) : 0 ≤ A.boost B r k :=
  mul_nonneg (mul_nonneg B.gain_pos.le (sq_nonneg _)) h

private theorem small_error {C δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ δ ≤ 1/2 := by
  have h : Tendsto (fun r : ℝ => C * r ^ δ) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hδ.ne', mul_zero, id_eq] using
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).rpow_const (.inr hδ.le)).const_mul C
  exact (h.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds

/-- A positive gain at the fixed-ratio mixing scale dominates the cost of
the disjoint-arm witness for all sufficiently small fixed separations. -/
theorem lower_of_boost (h : A.ReflectedData B) : NeutralPairLower A.F := by
  obtain ⟨C, δ, _, hδ, hd⟩ := h
  obtain ⟨_, _, hm⟩ := B.thermal
  refine A.lower_transfer B diagonal (fun r => (centered A.F (reflected r)).re)
    (fun _ hs _ hr hu => diagonal_limit hs (hs.pairScaling A.base) hr hu) ?_
  filter_upwards [hd, hm, small_error (C := C) hδ] with r hR ht he
  filter_upwards [hR, ht.1] with k hk hΔ
  filter_upwards [hk] with R hfk
  let M := mesh A.paperScale A.paperScale_pos k R
  have hp := A.boost_nonneg B r k hΔ
  have hhalf := mul_le_mul_of_nonneg_right he hp
  refine le_trans ?_ (M.centeredFK_lower true hfk (by linarith only [hp, hhalf]))
  change M.scale ^ 4 * (A.outer B k * A.boost B r k) / 4 ≤ _
  have hm := mul_le_mul_of_nonneg_left hhalf
    (mul_nonneg (pow_nonneg M.pos.le 4) (A.outer_nonneg B k))
  linarith only [hm]

/-- The sum lower bound requires only the positive boosting estimates. -/
theorem sum_lower_of_boost (h : A.SumData B) : NeutralPairSumLower A.F := by
  obtain ⟨_, _, hm⟩ := B.thermal
  refine A.lower_transfer B (fun M r => diagonal M r + exchanged M r)
    (fun r => (centered A.F (reflected r)).re + (centered A.F (cross r)).re) ?_ ?_
  · intro M hs r hr hu
    have hp := hs.pairScaling A.base
    simpa only [mul_add, Pi.add_apply] using
      (diagonal_limit hs hp hr hu).add (exchanged_limit hs hp hr hu)
  filter_upwards [h, hm] with r hR ht
  filter_upwards [hR, ht.1] with k hk hΔ
  filter_upwards [hk] with R hfk
  let M := mesh A.paperScale A.paperScale_pos k R
  have hp := A.boost_nonneg B r k hΔ
  exact (div_le_self (mul_nonneg (pow_nonneg M.pos.le 4)
    (mul_nonneg (A.outer_nonneg B k) hp)) (by norm_num : (1 : ℝ) ≤ 4)).trans
    (M.centeredFK_add_lower hfk hp)

end StatMech.ThreeState.SquareBox.ArmInput
