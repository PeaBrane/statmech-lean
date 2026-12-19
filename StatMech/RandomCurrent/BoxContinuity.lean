module

public import StatMech.RandomCurrent.BoxArms
public import StatMech.RandomCurrent.BoxBulk
public import StatMech.RandomCurrent.Energy
public import StatMech.RandomCurrent.Segment
public import StatMech.RandomCurrent.Vanish

/-!
# A finite-box route to continuity in three dimensions

We use two lengths. A fixed path of length s transfers a lower bound on the plus
magnetization to the ghost event at any site of a long segment. The second moment
estimate on segments of length r then rules this out as the box grows, followed by r
and finally s. Exponential transport costs are harmless in this order of limits.
-/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace StatMech.RandomCurrent.Box

variable {n r s : ℕ} {β K m : ℝ}

theorem magnetization_nonneg (hβ : 0 ≤ β) (x : Vertex n) : 0 ≤ magnetization β x :=
  corr_nonneg (fullGraph n) (fullCoupling_nonneg hβ) _

theorem magnetization_mul_le (hβ : 0 ≤ β) (x y : Vertex n) :
    magnetization β x * magnetization β y ≤ plus β x y := by
  have h := corr_mul_le (fullGraph n) (fullCoupling_nonneg hβ) univ
    (pair (some x) none) (pair (some y) none)
  rw [mask_univ, add_comm, pair_comm (some y) none, pair_add_pair] at h
  rwa [pair_comm none (some y)] at h

private theorem htanh (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

theorem ghost_lower (hβ : 0 < β) (hn : 2 * r ≤ n) (hs : 0 < s) (hr : 2 * s ≤ r)
    (hm : 0 ≤ m) (hl : ∀ x : Vertex n, m ≤ magnetization β x)
    (z : Start n) (hir : ∀ i j : ℕ, i < j → j < r →
      free β (line z i) (line z j) ≤ K / ↑(j - i)) (i : ℕ) (hi : i < r) :
    max 0 (Real.tanh β ^ s * (m ^ 2 - K / s)) ≤
      ghostProb (fullGraph n) (fullCoupling n β) (interior n) none (walk z i) := by
  have hJ := fullCoupling_nonneg (n := n) hβ.le
  refine max_le (ghostProb_nonneg _ hJ _ _ _) ?_
  obtain ⟨a, ha, hi'⟩ : ∃ a, a + s < r ∧ (i = a ∨ i = a + s) := by
    by_cases h : i < s
    · exact ⟨i, by omega, Or.inl rfl⟩
    · exact ⟨i-s, by omega, Or.inr (by omega)⟩
  obtain ⟨S, hS, hp, hprod⟩ := exists_segment_path (fullGraph n) (walk z)
    (J := fullCoupling n β) (window_subset r z) (htanh hβ) (Real.tanh_lt_one β).le
    (fun e he => le_of_eq (congrArg Real.tanh
      (fullCoupling_interior β (window_subset r z he)).symm))
    (show a ≤ a + s by omega) (show a+s-a ≤ s by omega)
    (fun k _ hk => by
      obtain ⟨e, he, h⟩ := walk_step hn z k (show k + 1 < r by omega)
      exact ⟨e, he, h.imp_right And.symm⟩)
  let x := line z a
  let y := line z (a+s)
  have hxy : free β x y ≤ K / s := by simpa [x, y] using hir a (a+s) (by omega) ha
  have hlower : m ^ 2 ≤ plus β x y := by
    rw [sq]
    exact (mul_le_mul (hl x) (hl y) hm (magnetization_nonneg hβ.le x)).trans
      (magnetization_mul_le hβ.le x y)
  have hδ : ∀ f, f ∉ interior n → (fullGraph n).src f = none ∨ (fullGraph n).dst f = none := by
    rintro (e | v) he
    · exact False.elim (he (inl_mem_interior e))
    · exact Or.inr rfl
  have hgap : 0 ≤ plus β x y - free β x y := by
    rw [← corr_mask_eq_free]
    exact sub_nonneg.mpr (corr_mono_mask _ hJ _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hlower hxy)
    (pow_nonneg (htanh hβ).le s)) ?_
  refine (mul_le_mul_of_nonneg_right hprod hgap).trans ?_
  change (∑ f ∈ S, _) = pair (some x) (some y) at hp
  rcases hi' with rfl | rfl
  · have h := path_mul_corr_gap_le _ none hJ hδ hS hp
    rw [corr_mask_eq_free] at h
    exact h
  · rw [pair_comm] at hp
    have h := path_mul_corr_gap_le _ none hJ hδ hS hp
    rw [pair_comm (some y) (some x), corr_mask_eq_free] at h
    exact h

def splitSum (β : ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ interior n, splitProb (fullGraph n) (fullCoupling n β) (interior n) none
    ((fullGraph n).src e) ((fullGraph n).dst e)

theorem split_average_tendsto (hβ : 0 < β) :
    Tendsto (fun n => splitSum β n / (starts n).card) atTop (𝓝 0) := by
  have hnn (l : ℕ) : 0 ≤ splitSum β l :=
    sum_nonneg fun _ _ => splitProb_nonneg _ (fullCoupling_nonneg hβ.le) _ _ _ _
  have h := GGR.edge_average_tendsto (count := splitSum β) (d := 3) (by decide)
    (tendsto_natCast_atTop_atTop (R := ℝ)) (1 / Real.tanh β ^ 2)
      (eventually_atTop.2 ⟨2, fun _ hn => ⟨hnn _, sum_splitProb_le hn hβ⟩⟩)
  have hu := h.const_mul 4
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun l => div_nonneg (hnn l) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2] with l hl
  have ht : (0 : ℝ) < (starts l).card := by
    exact_mod_cast card_pos.mpr (starts_nonempty hl)
  have hv : (0 : ℝ) < (l : ℝ) ^ 3 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ ht hv, mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast starts_card hl) (hnn l)

/-- The only correlation input is the free, axial inverse-distance estimate in finite
cubes. It suffices to check pairs in a fixed window, in all sufficiently large boxes. -/
def AxisBound (β K : ℝ) : Prop :=
  ∀ r : ℕ, ∀ᶠ n in atTop, ∀ (z : Start n) (i j : ℕ), i < j → j < r →
    free β (line z i) (line z j) ≤ K / ↑(j - i)

/-- Any uniform nonnegative lower bound on the plus magnetization vanishes. -/
theorem uniform_lower_eq_zero (hβ : 0 < β) (hK : 0 ≤ K) (hir : AxisBound β K)
    (hm : 0 ≤ m) (hl : ∀ᶠ n in atTop, ∀ x : Vertex n, m ≤ magnetization β x) : m = 0 := by
  refine vanish_of_bulk K (Real.tanh β) (1 / Real.tanh β ^ 2) hK (htanh hβ)
    (by positivity) _ (split_average_tendsto hβ) ?_
  intro s r hs hr
  filter_upwards [hl, hir r, eventually_ge_atTop (2*r)] with n hmn hfr hn
  let A := max 0 (Real.tanh β ^ s * (m ^ 2 - K / s))
  have hA : 0 ≤ A := le_max_left _ _
  have havg := bulk_average hn (show 0 < r by omega) hβ hK hfr
  rw [show ∀ a b c d : ℝ, a * (b * (c / d)) = a * (b * c) / d from
    fun _ _ _ _ => by rw [← mul_div_assoc, ← mul_div_assoc]]
  refine le_trans ?_ havg
  have ht : (0 : ℝ) < (starts n).card := by
    exact_mod_cast card_pos.mpr (starts_nonempty (n := n) (by omega))
  rw [le_div_iff₀ ht, mul_comm]
  calc
    _ = ∑ _z ∈ starts n, A ^ 2 := by simp [A]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => pow_le_pow_left₀ hA ?_ _
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < r by omega) : (0 : ℝ) < r), mul_comm]
      simpa only [sum_const, card_range, nsmul_eq_mul] using
        (sum_le_sum (s := range r) fun i hi =>
          ghost_lower hβ hn hs hr hm hmn z (hfr z) i (mem_range.mp hi))

end StatMech.RandomCurrent.Box
