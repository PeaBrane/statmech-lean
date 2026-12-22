module

public import StatMech.Percolation.CriticalDensity.InterfaceBasic

/-!
# Large internal clusters have density at most `θ`

In a long interval the points whose internal cluster has at least `A` points have density at most
`θ_K + ε` in every set of at most `L` points, up to `ε L`, with probability close to `1`. The bound
is uniform over all intervals and all sets of points.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config Pair)
namespace StatMech.Excess
namespace Interface

/-- A smaller interval sees a part of what a larger one sees. -/
theorem pull_see {a a' : ℤ} {b n N : ℕ} (h : b + n ≤ N) (ha : a' = a + b) (ω : Config 1) :
    pull b h (see a N ω) = see a' n ω := by
  funext e
  have shifted (i : ℕ) : a + ((i + b : ℕ) : ℤ) = a' + (i : ℤ) := by omega
  exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (shifted _) (shifted _))

/-- The event that the cluster of `x` inside `{x - R, …, x + R}` has at least `A` points. -/
def window (A R : ℕ) (x : ℕ) : Set (Config 1) :=
  {ω | A ≤ size (interval (2 * R + 1)) (openBonds (see ((x : ℤ) - R) (2 * R + 1) ω)) (center R)}

/-- The cluster of `x` reaches size `A` inside the window of radius `R'` but not inside that of
radius `R`. -/
def windowGap (A R R' : ℕ) (x : ℕ) : Set (Config 1) := window A R' x \ window A R x

theorem measurableSet_window (A R x : ℕ) : MeasurableSet (window A R x) :=
  measurableSet_see _ _ fun ξ ↦ A ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)

theorem lineLaw_window (K : ℕ → ℝ≥0) (A R x : ℕ) :
    (lineLaw K).real (window A R x) = boxMean K (large A) R := by
  refine (lineLaw_see K ((x : ℤ) - R) _ fun ξ ↦
    A ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R)).trans ?_
  unfold boxMean siteMean large
  congr 1
  funext ξ
  split_ifs <;> rfl

theorem window_mono (A x : ℕ) {R R' : ℕ} (h : R ≤ R') : window A R x ⊆ window A R' x := by
  intro ω hω
  have h' : R' - R + (2 * R + 1) ≤ 2 * R' + 1 := by omega
  have hs := size_pull (R' - R) h' (see ((x : ℤ) - R') (2 * R' + 1) ω) (center R)
  have hc : shift (R' - R) h' (center R) = center R' := Fin.ext (Nat.add_sub_cancel' h)
  rw [pull_see h' (a' := (x : ℤ) - R) (by omega), hc] at hs
  exact le_trans hω hs

/-- A point with a large internal cluster has a large cluster in a wide window. -/
theorem mem_window_of_internal {A n R : ℕ} (hR : n ≤ R) {ω : Config 1} {x : Fin n}
    (h : A ≤ (internalCluster n ω x).card) : ω ∈ window A R x := by
  refine window_mono A x hR ?_
  have hx := x.2
  have h' : n - (x : ℕ) + n ≤ 2 * n + 1 := by omega
  have hs := size_pull (n - (x : ℕ)) h' (see (((x : ℕ) : ℤ) - n) (2 * n + 1) ω) x
  have hc : shift (n - (x : ℕ)) h' x = center n := Fin.ext (Nat.add_sub_cancel' x.2.le)
  rw [pull_see h' (a' := 0) (by omega), hc] at hs
  exact le_trans h hs

theorem lineLaw_window_inter (K : ℕ → ℝ≥0) (A R : ℕ) {x y : ℕ}
    (h : x + 2 * R < y ∨ y + 2 * R < x) :
    (lineLaw K).real (window A R x ∩ window A R y) = boxMean K (large A) R ^ 2 := by
  have := lineLaw_inter K (ι₁ := linePair ((x : ℤ) - R) (2 * R + 1))
    (ι₂ := linePair ((y : ℤ) - R) (2 * R + 1)) (linePair_ne (by omega))
    (fun ξ ↦ A ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R))
    (fun ξ ↦ A ≤ size (interval (2 * R + 1)) (openBonds ξ) (center R))
  refine this.trans ?_
  rw [sq]
  exact congrArg₂ (· * ·) (lineLaw_window K A R x) (lineLaw_window K A R y)

theorem card_near_le {n : ℕ} (I : Finset (Fin n)) (R : ℕ) (x : Fin n) :
    (I.filter fun y : Fin n ↦ (y : ℕ) ≤ x + 2 * R ∧ (x : ℕ) ≤ y + 2 * R).card ≤ 4 * R + 1 := by
  rw [← card_range (4 * R + 1)]
  refine card_le_card_of_injOn (fun y : Fin n ↦ (y : ℕ) + 2 * R - x) (fun y hy ↦ ?_)
    fun y hy z hz hyz ↦ ?_
  · have := (mem_filter.mp hy).2
    simp only [coe_range, Set.mem_Iio]
    omega
  · have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    simp only at hyz
    exact Fin.ext (by omega)

end Interface

open Interface

/-- The ceiling. For every kernel `K` and every `ε > 0` there is a size `A` such that for all large
`L` the following holds with probability as close to `1` as desired, uniformly over all intervals
`{0, …, n - 1}` and all sets `I` of at most `L` of its points: at most `θ_K |I| + ε L` points of `I`
have an internal cluster with at least `A` points. -/
theorem lineLaw_ceiling (K : ℕ → ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, ∀ δ > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n, ∀ I : Finset (Fin n), I.card ≤ L →
      (lineLaw K).real {ω | theta K * I.card + ε * L <
        ((I.filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ)} ≤ δ := by
  obtain ⟨A, hA⟩ := ((tendsto_large K).eventually_lt_const
    (lt_add_of_pos_right (theta K) (by positivity : 0 < ε / 4))).exists
  refine ⟨A, fun δ hδ ↦ ?_⟩
  have hlim := tendsto_boxMean (K := K) (large_mono A) (large_le_one A)
  obtain ⟨R, hR⟩ := (hlim.eventually_const_lt
    (sub_lt_self (clusterMean K (large A)) (by positivity : 0 < δ * ε / 8))).exists
  have hbox (R : ℕ) : boxMean K (large A) R ≤ clusterMean K (large A) :=
    le_ciSup (bddAbove_boxMean (large_le_one A)) R
  set p := boxMean K (large A) R
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (8 * (4 * R + 1 : ℕ) / (ε ^ 2 * δ))
  refine ⟨L₀, fun L hL n I hI ↦ ?_⟩
  have hLr : 8 * (4 * R + 1 : ℕ) / (ε ^ 2 * δ) < (L : ℝ) := hL₀.trans_le (Nat.cast_le.mpr hL)
  have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hLr
  have hIr : (I.card : ℝ) ≤ L := Nat.cast_le.mpr hI
  set R' := max n R
  have hsub : {ω | theta K * I.card + ε * L <
      ((I.filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ)} ⊆
      {ω | p * I.card + ε * L / 2 ≤ (I.filter fun x : Fin n ↦ ω ∈ window A R x).card} ∪
      {ω | ε * L / 4 ≤ (I.filter fun x : Fin n ↦ ω ∈ windowGap A R R' x).card} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    obtain ⟨h₁, h₂⟩ := hn
    have h₃ : theta K * I.card + ε * L <
      ((I.filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ) := hω
    have h₄ : ((I.filter fun x ↦ A ≤ (internalCluster n ω x).card).card : ℝ) ≤
        (I.filter fun x : Fin n ↦ ω ∈ window A R x).card +
          (I.filter fun x : Fin n ↦ ω ∈ windowGap A R R' x).card := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ((card_le_card fun x hx ↦ ?_).trans (card_union_le _ _))
      obtain ⟨hxI, hx⟩ := mem_filter.mp hx
      have hw := mem_window_of_internal (le_max_left n R) hx
      by_cases h : ω ∈ window A R x
      · exact mem_union_left _ (mem_filter.mpr ⟨hxI, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hxI, hw, h⟩)
    have h₅ : p * I.card ≤ theta K * I.card + ε / 4 * L := by
      have : p ≤ theta K + ε / 4 := (hbox R).trans hA.le
      have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) I.card)
      nlinarith
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have b₁ : (lineLaw K).real
      {ω | p * I.card + ε * L / 2 ≤ (I.filter fun x : Fin n ↦ ω ∈ window A R x).card} ≤ δ / 2 := by
    refine (card_events_le I (Y := fun x : Fin n ↦ window A R x)
      (fun x ↦ measurableSet_window A R x) (fun x _ ↦ lineLaw_window K A R x)
      (C := 4 * R + 1) (fun x _ ↦ (card_le_card fun y hy ↦ ?_).trans (card_near_le I R x))
      (by positivity : 0 < ε * L / 2)).trans ?_
    · obtain ⟨hyI, hy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hyI, ?_⟩
      by_contra h
      exact hy (lineLaw_window_inter K A R (by omega))
    · rw [div_lt_iff₀ (by positivity)] at hLr
      rw [div_le_iff₀ (by positivity)]
      have : ((4 * R + 1 : ℕ) : ℝ) * I.card ≤ (4 * R + 1 : ℕ) * L :=
        mul_le_mul_of_nonneg_left hIr (Nat.cast_nonneg _)
      have h := mul_le_mul_of_nonneg_right hLr.le hLpos.le
      nlinarith
  have b₂ : (lineLaw K).real {ω | ε * L / 4 ≤
      (I.filter fun x : Fin n ↦ ω ∈ windowGap A R R' x).card} ≤ δ / 2 := by
    refine (card_events_markov (μ := lineLaw K) I
      (Y := fun x : Fin n ↦ windowGap A R R' x)
      (fun x ↦ (measurableSet_window A R' x).diff (measurableSet_window A R x))
      (p := δ * ε / 8) (fun x _ ↦ ?_) (by positivity : 0 < ε * L / 4)).trans ?_
    · rw [windowGap, measureReal_sdiff (window_mono A x (le_max_right n R))
        (measurableSet_window A R x), lineLaw_window, lineLaw_window]
      have := hbox R'
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hIr (by positivity : 0 ≤ δ * ε / 8)
      nlinarith
  linarith

end StatMech.Excess
