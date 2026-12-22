module

public import StatMech.Percolation.CriticalDensity.Defs

/-!
# Right-continuity of the density of the infinite cluster

Adding a kernel of small total rate `ℓ` raises the density of the infinite cluster by at most the
probability that the added pairs touch the old cluster of `0`. For clusters with fewer than `M`
points this probability is at most `2 ℓ M`. Letting first `ℓ → 0` and then `M → ∞` shows that the
density does not jump from the right.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
namespace StatMech.Excess

variable {K H J D : ℕ → ℝ≥0}

namespace RightContinuity

/-- The density of the infinite cluster increases with the rates. -/
theorem theta_mono_rates (hHK : H ≤ K) : theta H ≤ theta K :=
  le_of_tendsto_of_tendsto' (tendsto_large H) (tendsto_large K) fun M ↦
    clusterMean_mono_rates (large_mono M) (large_le_one M) hHK

/-- Adding a kernel of total rate `ℓ > 0` raises the density to at most
`P_H(|C| ≥ M) + 2 ℓ M`. -/
theorem theta_add_le (hD : Summable D) (hl : 0 < ∑' d, (D (d + 1) : ℝ)) (M : ℕ) :
    theta (H + D) ≤ clusterMean H (large M) + 2 * (∑' d, (D (d + 1) : ℝ)) * M := by
  set c := 2 * ∑' d, (D (d + 1) : ℝ)
  have hc : 0 < c := by positivity
  refine (theta_le_hit hD hl).trans (clusterMean_le_add (hit_mono hc.le)
    (fun n ↦ (hit_mem_Icc hc.le n).2) (large_mono M) (large_le_one M) fun n ↦ ?_)
  unfold large
  split_ifs with h
  · exact (hit_mem_Icc hc.le n).2.trans (le_add_of_nonneg_right (by positivity))
  · have h₁ : (n : ℝ) ≤ M := Nat.cast_le.mpr (not_le.mp h).le
    have h₂ := Real.add_one_le_exp (-(c * n))
    have h₃ := mul_le_mul_of_nonneg_left h₁ hc.le
    unfold hit
    linarith

end RightContinuity

open RightContinuity in
/-- The density of the infinite cluster is continuous from the right in the coupling. -/
theorem continuousWithinAt_theta (hJ : Summable J) {β : ℝ} (hβ : 0 ≤ β) :
    ContinuousWithinAt (kernel J hJ).theta (Set.Ici β) β := by
  have hθ {b : ℝ} (hb : 0 ≤ b) : (kernel J hJ).theta b = theta (b.toNNReal • J) := by
    rw [theta_smul hJ, Real.coe_toNNReal b hb]
  -- A kernel above `J` with positive total rate.
  let J' : ℕ → ℝ≥0 := J + Pi.single 1 1
  have hJ' : Summable J' := hJ.add (hasSum_pi_single 1 1).summable
  set L : ℝ := ∑' d, (J' (d + 1) : ℝ)
  have hL : 0 < L := by
    refine (summable_shift hJ').tsum_pos (fun _ ↦ NNReal.coe_nonneg _) 0 ?_
    simp only [J', Pi.add_apply, zero_add, Pi.single_eq_same]
    positivity
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    refine ha.trans_le ?_
    rw [hθ hβ, hθ (hβ.trans hb)]
    exact theta_mono_rates fun d ↦ mul_le_mul_left (Real.toNNReal_le_toNNReal hb) _
  · rw [hθ hβ] at hb
    obtain ⟨M, hM⟩ := ((tendsto_large (β.toNNReal • J)).eventually_lt_const hb).exists
    have ht : Tendsto (fun b' : ℝ ↦ clusterMean (β.toNNReal • J) (large M) +
        2 * ((b' - β) * L) * M) (𝓝[≥] β) (𝓝 (clusterMean (β.toNNReal • J) (large M))) := by
      have hc : Continuous fun b' : ℝ ↦ clusterMean (β.toNNReal • J) (large M) +
          2 * ((b' - β) * L) * M := by fun_prop
      simpa using (hc.tendsto β).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually_lt_const hM, self_mem_nhdsWithin] with b' h₁ h₂
    rcases (show β ≤ b' from h₂).eq_or_lt with rfl | h₂
    · rwa [hθ hβ]
    refine lt_of_le_of_lt ?_ h₁
    have hδ : 0 < b' - β := sub_pos.mpr h₂
    let D : ℕ → ℝ≥0 := fun d ↦ (b' - β).toNNReal * J' d
    have hD : Summable D := hJ'.mul_left _
    have hDs : ∑' d, (D (d + 1) : ℝ) = (b' - β) * L := by
      refine Eq.trans (tsum_congr fun d ↦ ?_) tsum_mul_left
      simp [D, hδ.le]
    rw [hθ (hβ.trans h₂.le), ← hDs]
    refine le_trans (theta_mono_rates fun d ↦ ?_) (theta_add_le hD (hDs ▸ by positivity) M)
    rw [← NNReal.coe_le_coe]
    simp only [D, J', Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      Real.coe_toNNReal _ hβ, Real.coe_toNNReal _ hδ.le, Real.coe_toNNReal _ (hβ.trans h₂.le)]
    have := mul_nonneg hδ.le (NNReal.coe_nonneg ((Pi.single 1 1 : ℕ → ℝ≥0) d))
    linarith

end StatMech.Excess
