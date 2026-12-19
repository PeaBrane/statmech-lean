module

public import StatMech.RandomCurrent.BoxWalk
public import StatMech.RandomCurrent.FarPair

/-! Finite cubic version of the bulk ghost estimate. The deterministic path comparison
costs exponentially in the segment length, sufficient for the fixed-separation limit. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

theorem bulk_average {n r : ℕ} {β K : ℝ} (hn : 2 * r ≤ n) (hr : 0 < r) (hβ : 0 < β)
    (hK : 0 ≤ K) (hir : ∀ (z : Start n) (i j : ℕ), i < j → j < r →
      free β (line z i) (line z j) ≤ K / ↑(j - i)) :
    (∑ z ∈ starts n, ((∑ i ∈ range r,
      ghostProb (fullGraph n) (fullCoupling n β) (interior n) none (walk z i)) / r) ^ 2) /
        (starts n).card ≤
      (1 + 2 * K * (1 + Real.log r)) / r +
      (1 + 1 / Real.tanh β ^ 2) ^ r * (r * ∑ e ∈ interior n,
        splitProb (fullGraph n) (fullCoupling n β) (interior n) none
          ((fullGraph n).src e) ((fullGraph n).dst e)) / (starts n).card := by
  have ht : 0 < Real.tanh β ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact pow_pos (div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)) _
  refine bulk_average_of_walk (fullGraph n) (fullCoupling_nonneg hβ.le) (interior n) none
    (starts n) (starts_nonempty (by omega)) walk hr (interior n) (window r)
    (fun z _ ↦ window_subset r z) (fun e _ ↦ window_overlap hn e) hK
    (one_div_nonneg.mpr ht.le) ?_ (Subset.refl _) ?_ (fun z _ ↦ walk_step hn z)
  · intro z _ i j hij hj
    rw [walk, walk, corr_mask_eq_free]
    exact hir z i j hij hj
  · intro e he
    rw [fullCoupling_interior β he, one_div_mul_cancel ht.ne']

end StatMech.RandomCurrent.Box
