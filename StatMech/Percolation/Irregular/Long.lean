module

public import StatMech.Percolation.Irregular.Dust
public import StatMech.Percolation.PowersOfTwo.OneDistance

/-!
# Long pairs at small clusters

If the cluster of `x` on the line has at least `n` points, but fewer than `n` of them are found
inside an interval, then on one side of `x` the open pairs that touch the cluster cover the whole
interval (`covered_side`). The pairs longer than `D` cover few places: averaged over the points `x`
of the interval, the number of places covered by them is at most `2 n` times
`∑_{d > D} min d N * K d` (`sum_real_long_le`). This average needs no independence, since fewer than
`n` points `x` lie in a small cluster that touches a given pair.
-/

@[expose] public section
noncomputable section
open Classical NNReal ENNReal Finset MeasureTheory
open Peapods.LongRange (Config Vertex Connected Adj)
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Travel
open TwoClusters (seenFrom)
open OneDistance (connected_seenFrom_iff measure_open_le)

variable {K : ℕ → ℝ≥0} {D N n : ℕ} {ω : Config 1} {x : Fin N}

/-- The open pairs inside `{1, …, N}`. The point `i : Fin N` stands for `i + 1`. -/
def inside (N : ℕ) (ω : Config 1) : Finset (IntervalEdge N) := openBonds (see 1 N ω)

/-- An open pair `{y, v}` that satisfies `S`, with `y` in the cluster of `x` inside the interval,
covers the place between `t` and `t + 1`. -/
def Covered (S : ℤ → ℤ → Prop) (ω : Config 1) (x : Fin N) (t : ℕ) : Prop :=
  ∃ (y : Fin N) (v : ℤ), (interval N).Linked (inside N ω) x y ∧ S (y : ℕ) v ∧
    ω s(point (1 + (y : ℕ)), point (1 + v)) = true ∧
      (((y : ℕ) : ℤ) ≤ t ∧ (t : ℤ) < v ∨ v ≤ t ∧ (t : ℤ) < (y : ℕ))

/-- **One side is covered.** -/
theorem covered_side (hn : seenFrom ((x : ℕ) + 1) ω ∈ LargeAt n)
    (hs : size (interval N) (inside N ω) x < n) :
    (∀ t : ℕ, (x : ℕ) ≤ t → t < N → Covered (fun _ _ ↦ True) ω x t) ∨
      ∀ t : ℕ, t < (x : ℕ) → Covered (fun _ _ ↦ True) ω x t := by
  by_contra! hno
  obtain ⟨⟨t₁, h₁, h₁', h₂⟩, t₂, h₃, h₄⟩ := hno
  obtain ⟨T, rfl, hT⟩ := hn
  have key {z : Vertex 1} (hz : Connected ω (point (1 + (x : ℕ))) z) : ∃ y : Fin N,
      z = point (1 + (y : ℕ)) ∧ (interval N).Linked (inside N ω) x y ∧ t₂ < (y : ℕ) ∧
        (y : ℕ) ≤ t₁ := by
    induction hz with
    | refl => exact ⟨x, rfl, rfl, h₃, h₁⟩
    | @tail b c _ hbc ih =>
      obtain ⟨y, rfl, hy, h₅, h₆⟩ := ih
      obtain ⟨v, rfl⟩ : ∃ v : ℤ, c = point (1 + v) :=
        ⟨c 0 - 1, by rw [add_sub_cancel, point_apply_zero]⟩
      have h₇ : v ≤ t₁ := by
        by_contra! h
        exact h₂ ⟨y, v, hy, trivial, hbc.2, .inl ⟨by omega, h⟩⟩
      have h₈ : (t₂ : ℤ) < v := by
        by_contra! h
        exact h₄ ⟨y, v, hy, trivial, hbc.2, .inr ⟨h, by omega⟩⟩
      obtain ⟨w, rfl⟩ : ∃ w : ℕ, v = w := ⟨v.toNat, by omega⟩
      refine ⟨⟨w, by omega⟩, rfl, hy.trans ?_, by simp only; omega, by simp only; omega⟩
      exact (linked_see_iff _ _ ω _ _).mpr (.single hbc)
  refine hs.not_ge ?_
  have hx (y : Vertex 1) (hy : y ∈ T) :
      Connected ω (point (1 + (x : ℕ))) (y + point (1 + (x : ℕ))) := by
    have h := connected_seenFrom_iff.mp (hT y hy)
    rwa [zero_add, show ((x + 1 : ℕ) : ℤ) = 1 + (x : ℕ) by push_cast; ring] at h
  have : Nonempty (Fin N) := ⟨x⟩
  choose! f hf using fun y hy ↦ key (hx y hy)
  refine card_le_card_of_injOn f (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, (hf y hy).2.1⟩)
    fun y hy z hz h ↦ ?_
  have h₅ := (hf y hy).1
  rw [h, ← (hf z hz).1] at h₅
  exact add_right_cancel h₅

/-! ### The long pairs -/

/-- The number of places of an interval with `N` points that a pair of length `d` can cover, if the
pair is longer than `D`. -/
def reach (D N d : ℕ) : ℕ := if D < d then min d N else 0

/-- `∑_{d > D} min d N * K d`. -/
def longPart (K : ℕ → ℝ≥0) (D N : ℕ) : ℝ :=
  ∑' d : ℕ, if D < d then ((min d N : ℕ) : ℝ) * K d else 0

theorem longPart_nonneg (K : ℕ → ℝ≥0) (D N : ℕ) : 0 ≤ longPart K D N :=
  tsum_nonneg fun d ↦ by split_ifs <;> positivity

theorem summable_long (hK : Summable K) (D N : ℕ) :
    Summable fun d : ℕ ↦ if D < d then ((min d N : ℕ) : ℝ) * K d else 0 := by
  refine .of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity) (fun d ↦ ?_)
    ((NNReal.summable_coe.mpr hK).mul_left (N : ℝ))
  split_ifs
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (K d).2
  · positivity

/-- The places covered by the long open pairs at the point `y`. -/
def jumps (D N : ℕ) (ω : Config 1) (y : ℕ) : ℝ≥0∞ :=
  ∑' d : ℕ, ((if ω s(point (1 + y), point (1 + ((y : ℤ) + d))) = true then (reach D N d : ℝ≥0∞)
    else 0) + if ω s(point (1 + y), point (1 + ((y : ℤ) - d))) = true then (reach D N d : ℝ≥0∞)
    else 0)

theorem measurableSet_open (e : Peapods.LongRange.Pair 1) :
    MeasurableSet {ω : Config 1 | ω e = true} :=
  measurableSet_eq_fun (measurable_pi_apply e) measurable_const

theorem measurable_jump (e : Peapods.LongRange.Pair 1) (c : ℝ≥0∞) :
    Measurable fun ω : Config 1 ↦ if ω e = true then c else 0 :=
  .ite (measurableSet_open e) measurable_const measurable_const

theorem measurable_jump_add (e e' : Peapods.LongRange.Pair 1) (c : ℝ≥0∞) :
    Measurable fun ω : Config 1 ↦ (if ω e = true then c else 0) + if ω e' = true then c else 0 :=
  (measurable_jump e c).add (measurable_jump e' c)

theorem measurable_jumps (D N y : ℕ) : Measurable fun ω ↦ jumps D N ω y :=
  .tsum fun _ ↦ measurable_jump_add _ _ _

theorem lintegral_jump_le (K : ℕ → ℝ≥0) {u v : ℤ} {d : ℕ} (h : (u - v).natAbs = d) (c : ℝ≥0∞) :
    ∫⁻ ω, (if ω s(point u, point v) = true then c else 0) ∂lineLaw K ≤ c * K d := by
  have h₁ : (fun ω : Config 1 ↦ if ω s(point u, point v) = true then c else 0) =
      {ω | ω s(point u, point v) = true}.indicator fun _ ↦ c := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [h₁, lintegral_indicator_const (measurableSet_open _)]
  refine mul_le_mul_right ?_ c
  refine (measure_open_le K _).trans_eq ?_
  rw [pairRate_mk]
  simp only [point, h]

theorem lintegral_jumps_le (hK : Summable K) (D N y : ℕ) :
    ∫⁻ ω, jumps D N ω y ∂lineLaw K ≤ ENNReal.ofReal (2 * longPart K D N) := by
  unfold jumps
  rw [lintegral_tsum fun _ ↦ (measurable_jump_add _ _ _).aemeasurable]
  have h₁ : ENNReal.ofReal (2 * longPart K D N) =
      ∑' d : ℕ, ((reach D N d : ℝ≥0∞) * K d + reach D N d * K d) := by
    rw [longPart, ← _root_.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun d ↦ by split_ifs <;> positivity) ((summable_long hK D N).mul_left 2)]
    refine tsum_congr fun d ↦ ?_
    rw [← two_mul, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, reach]
    split_ifs
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    · simp
  rw [h₁]
  refine tsum_le_tsum fun d ↦ ?_
  rw [lintegral_add_left (measurable_jump _ _)]
  exact add_le_add (lintegral_jump_le K (by omega) _) (lintegral_jump_le K (by omega) _)

/-- The pair is longer than `D`. -/
def IsLong (D : ℕ) (u v : ℤ) : Prop := D < (u - v).natAbs

theorem card_long_le (ω : Config 1) (x : Fin N) :
    (#{t ∈ range N | Covered (IsLong D) ω x t} : ℝ≥0∞) ≤
      ∑ y with (interval N).Linked (inside N ω) x y, jumps D N ω (y : ℕ) := by
  let R (y d : ℕ) (t : ℕ) : ℝ≥0∞ :=
    if ω s(point (1 + y), point (1 + ((y : ℤ) + d))) = true ∧ D < d ∧ y ≤ t ∧ t < y + d
      then 1 else 0
  let L (y d : ℕ) (t : ℕ) : ℝ≥0∞ :=
    if ω s(point (1 + y), point (1 + ((y : ℤ) - d))) = true ∧ D < d ∧ y ≤ t + d ∧ t < y
      then 1 else 0
  have hR (y d : ℕ) : ∑ t ∈ range N, R y d t ≤
      if ω s(point (1 + y), point (1 + ((y : ℤ) + d))) = true then (reach D N d : ℝ≥0∞) else 0 := by
    simp only [R]
    rw [sum_boole]
    split_ifs with h
    · refine Nat.cast_le.mpr ?_
      unfold reach
      split_ifs with h'
      · refine le_min ((card_le_card (t := Ico y (y + d)) fun t ht ↦ ?_).trans (by simp))
          ((card_filter_le _ _).trans (by simp))
        exact mem_Ico.mpr (mem_filter.mp ht).2.2.2
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t _ h ↦ h' h.2.1)).le
    · simp [h]
  have hL (y d : ℕ) : ∑ t ∈ range N, L y d t ≤
      if ω s(point (1 + y), point (1 + ((y : ℤ) - d))) = true then (reach D N d : ℝ≥0∞) else 0 := by
    simp only [L]
    rw [sum_boole]
    split_ifs with h
    · refine Nat.cast_le.mpr ?_
      unfold reach
      split_ifs with h'
      · refine le_min ((card_le_card (t := Ico (y - d) y) fun t ht ↦ ?_).trans ?_)
          ((card_filter_le _ _).trans (by simp))
        · have := (mem_filter.mp ht).2.2.2
          exact mem_Ico.mpr ⟨by omega, this.2⟩
        · rw [Nat.card_Ico]
          omega
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t _ h ↦ h' h.2.1)).le
    · simp [h]
  calc (#{t ∈ range N | Covered (IsLong D) ω x t} : ℝ≥0∞)
      = ∑ t ∈ range N, if Covered (IsLong D) ω x t then 1 else 0 := by rw [sum_boole]
    _ ≤ ∑ t ∈ range N, ∑ y with (interval N).Linked (inside N ω) x y,
          ∑' d : ℕ, (R (y : ℕ) d t + L (y : ℕ) d t) := by
        refine sum_le_sum fun t _ ↦ ?_
        split_ifs with h
        swap
        · exact zero_le
        obtain ⟨y, v, hy, hl, ho, h₁ | h₁⟩ := h
        all_goals
          unfold IsLong at hl
          refine le_trans ?_ (single_le_sum (f := fun y : Fin N ↦
            ∑' d : ℕ, (R (y : ℕ) d t + L (y : ℕ) d t)) (fun _ _ ↦ zero_le)
            (mem_filter.mpr ⟨mem_univ y, hy⟩))
        · obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = (y : ℕ) + d := ⟨(v - (y : ℕ)).toNat, by omega⟩
          refine le_trans ?_ (le_tsum _ d)
          refine le_trans (le_of_eq ?_) le_self_add
          exact (ite_eq_left ⟨ho, by omega, by omega, by omega⟩).symm
        · obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = (y : ℕ) - d := ⟨((y : ℕ) - v).toNat, by omega⟩
          refine le_trans ?_ (le_tsum _ d)
          refine le_trans (le_of_eq ?_) le_add_self
          exact (ite_eq_left ⟨ho, by omega, by omega, by omega⟩).symm
    _ = ∑ y with (interval N).Linked (inside N ω) x y,
          ∑' d : ℕ, (∑ t ∈ range N, R (y : ℕ) d t + ∑ t ∈ range N, L (y : ℕ) d t) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        exact tsum_congr fun d ↦ sum_add_distrib
    _ ≤ _ := sum_le_sum fun y _ ↦ tsum_le_tsum fun d ↦ add_le_add (hR _ d) (hL _ d)

/-- **The long pairs cover few places**, on the average over the points in small clusters. -/
theorem sum_real_long_le (hK : Summable K) (D N n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ x : Fin N, (lineLaw K).real {ω | size (interval N) (inside N ω) x < n ∧
      r ≤ #{t ∈ range N | Covered (IsLong D) ω x t}} ≤ n * N * (2 * longPart K D N) / r := by
  have hj : Measurable fun ω ↦ ∑ y : Fin N, jumps D N ω (y : ℕ) :=
    Finset.measurable_sum _ fun y _ ↦ measurable_jumps D N y
  let E (x : Fin N) : Set (Config 1) := {ω | size (interval N) (inside N ω) x < n ∧
    r ≤ #{t ∈ range N | Covered (IsLong D) ω x t}}
  let f (x : Fin N) (ω : Config 1) : ℝ≥0∞ := if size (interval N) (inside N ω) x < n then
    ∑ y with (interval N).Linked (inside N ω) x y, jumps D N ω (y : ℕ) else 0
  have hfm (x : Fin N) : Measurable (f x) := by
    have h (P : Finset (IntervalEdge N) → Prop) : MeasurableSet {ω : Config 1 | P (inside N ω)} :=
      Interface.measurableSet_see 1 N fun ξ ↦ P (openBonds ξ)
    refine .ite (h fun A ↦ size (interval N) A x < n) ?_ measurable_const
    simp only [sum_filter]
    exact Finset.measurable_sum _ fun y _ ↦
      .ite (h fun A ↦ (interval N).Linked A x y) (measurable_jumps D N y) measurable_const
  have h₁ (x : Fin N) : ENNReal.ofReal r * lineLaw K (E x) ≤ ∫⁻ ω, f x ω ∂lineLaw K := by
    refine le_trans (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _)
      (mul_meas_ge_le_lintegral (hfm x) (ENNReal.ofReal r))
    obtain ⟨h₁, h₂⟩ := hω
    have h₃ : f x ω = ∑ y with (interval N).Linked (inside N ω) x y, jumps D N ω (y : ℕ) :=
      ite_eq_left h₁
    rw [Set.mem_ofPred_eq, h₃]
    refine le_trans ?_ (card_long_le ω x)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h₂
  have h₂ (ω : Config 1) : ∑ x, f x ω ≤ n * ∑ y : Fin N, jumps D N ω (y : ℕ) := by
    have h₃ (x : Fin N) : f x ω = ∑ y : Fin N, if size (interval N) (inside N ω) x < n ∧
        (interval N).Linked (inside N ω) x y then jumps D N ω (y : ℕ) else 0 := by
      simp only [f, sum_filter]
      split_ifs with h
      · simp only [h, true_and]
      · simp only [h, false_and, ite_false, sum_const_zero]
    simp only [h₃]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_left (Nat.cast_le.mpr ?_) _
    rcases (univ.filter fun x ↦ size (interval N) (inside N ω) x < n ∧
      (interval N).Linked (inside N ω) x y).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, card_empty]
      exact Nat.zero_le _
    · obtain ⟨-, h₄, h₅⟩ := mem_filter.mp hx
      rw [size_eq_of_linked _ h₅] at h₄
      refine (card_le_card fun z hz ↦ ?_).trans h₄.le
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2.symm⟩
  have h₃ : ENNReal.ofReal r * ∑ x, lineLaw K (E x) ≤
      ENNReal.ofReal (n * N * (2 * longPart K D N)) := by
    calc _ ≤ ∑ x, ∫⁻ ω, f x ω ∂lineLaw K := by
          rw [mul_sum]
          exact sum_le_sum fun x _ ↦ h₁ x
      _ = ∫⁻ ω, ∑ x, f x ω ∂lineLaw K := (lintegral_finsetSum _ fun x _ ↦ hfm x).symm
      _ ≤ ∫⁻ ω, n * ∑ y : Fin N, jumps D N ω (y : ℕ) ∂lineLaw K := lintegral_mono h₂
      _ = n * ∑ y : Fin N, ∫⁻ ω, jumps D N ω (y : ℕ) ∂lineLaw K := by
          rw [lintegral_const_mul _ hj, lintegral_finsetSum univ
            (f := fun (y : Fin N) ω ↦ jumps D N ω (y : ℕ)) fun y _ ↦ measurable_jumps D N y]
      _ ≤ n * ∑ _y : Fin N, ENNReal.ofReal (2 * longPart K D N) :=
          mul_le_mul_right (sum_le_sum fun (y : Fin N) _ ↦ lintegral_jumps_le hK D N (y : ℕ)) _
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hL := longPart_nonneg K D N
  rw [le_div_iff₀ hr, mul_comm]
  have h₄ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₃
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top _ _] at h₄
  exact h₄

end Travel
end StatMech.Excess
