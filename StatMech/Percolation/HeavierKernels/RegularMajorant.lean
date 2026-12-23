module

public import StatMech.Percolation.HeavierKernels.RegularLevels
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kernels with a regular majorant

If `J d ≤ f d` for large `d`, where `f v ≤ A (u / v) ^ s f u` for large `u` and all `v ≥ u` with
some `s > 1`, and if `J d ≥ c f d` on a set of positive lower density, then the condition on the
large couplings holds.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

namespace RegularMajorant

theorem rpow_neg_succ_le {s : ℝ} (hs : 1 < s) {d : ℕ} (hd : 0 < d) :
    ((d + 1 : ℕ) : ℝ) ^ (-s) ≤
      (d : ℝ) ^ (1 - s) / (s - 1) - ((d + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  have hy : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set x : ℝ := ((d + 1 : ℕ) : ℝ) with hx
  have hx₀ : 0 < x := by positivity
  have hxy : (d : ℝ) = x - 1 := by rw [hx]; push_cast; ring
  have h₁ : (d : ℝ) ^ (1 - s) = x ^ (1 - s) * ((d : ℝ) / x) ^ (1 - s) := by
    rw [← Real.mul_rpow hx₀.le (by positivity), mul_div_cancel₀ _ hx₀.ne']
  have h₂ : 1 + (s - 1) * x⁻¹ ≤ ((d : ℝ) / x) ^ (1 - s) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx₀)
    rw [Real.rpow_def_of_pos (div_pos hy hx₀)]
    have hexp := Real.add_one_le_exp (Real.log (d / x) * (1 - s))
    have : (d : ℝ) / x - 1 = -x⁻¹ := by rw [hxy]; field_simp; ring
    rw [this] at hlog
    nlinarith
  have h₃ : x ^ (-s) = x ^ (1 - s) * x⁻¹ := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx₀]
    ring_nf
  rw [← _root_.sub_div, le_div_iff₀ hs', h₁, h₃]
  have := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hx₀.le (1 - s))
  linarith

/-- The powers `d ^ (-s)` beyond `N`. -/
def tail (s : ℝ) (N d : ℕ) : ℝ := if N ≤ d then ((d + 1 : ℕ) : ℝ) ^ (-s) else 0

theorem tail_nonneg (s : ℝ) (N d : ℕ) : 0 ≤ tail s N d := by
  unfold tail
  split_ifs <;> positivity

theorem sum_tail_le {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ d ∈ range M, tail s N d ≤ (N : ℝ) ^ (1 - s) / (s - 1) := by
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  have h (j : ℕ) : ∑ d ∈ range (N + j), tail s N d ≤
      (N : ℝ) ^ (1 - s) / (s - 1) - ((N + j : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
    induction j with
    | zero =>
      rw [add_zero, sub_self]
      exact (sum_eq_zero fun d hd ↦ ite_eq_right (not_le.mpr (mem_range.mp hd))).le
    | succ j ih =>
      rw [← add_assoc, sum_range_succ, tail, ite_eq_left (Nat.le_add_right N j)]
      have := rpow_neg_succ_le hs (d := N + j) (by omega)
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left M N)) fun _ _ _ ↦
    tail_nonneg _ _ _).trans ((h M).trans (sub_le_self _ (by positivity)))

theorem summable_tail {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 0 < N) : Summable (tail s N) :=
  summable_of_sum_range_le (tail_nonneg s N) (sum_tail_le hs hN)

theorem crossing_double_le (hJ : Summable J) {s A F : ℝ} (hs : 1 < s) {N : ℕ} (hN : 0 < N)
    (hF : 0 ≤ A * F) (h : ∀ d ≥ N, (J d : ℝ) ≤ A * ((N : ℝ) / d) ^ s * F) :
    crossing J (2 * N) ≤ crossing J N + A / (s - 1) * (N ^ 2 * F) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  set C := N * (A * F * (N : ℝ) ^ s)
  have hC : 0 ≤ C := by positivity
  have hsum := (summable_tail hs hN).mul_left C
  have hterm (d : ℕ) : (min (d + 1) (2 * N) : ℕ) * (J (d + 1) : ℝ) ≤
      (min (d + 1) N : ℕ) * (J (d + 1) : ℝ) + C * tail s N d := by
    unfold tail
    split_ifs with hd
    · have h₁ : min (d + 1) (2 * N) ≤ min (d + 1) N + N := by omega
      have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h₁)
        (NNReal.coe_nonneg (J (d + 1)))
      rw [Nat.cast_add, add_mul] at h₂
      have h₃ := mul_le_mul_of_nonneg_left (h (d + 1) (by omega)) hN'.le
      rw [Real.div_rpow hN'.le (by positivity)] at h₃
      rw [Real.rpow_neg (by positivity)]
      refine h₂.trans (add_le_add_right (h₃.trans_eq ?_) _)
      ring
    · rw [min_eq_left (by omega : d + 1 ≤ 2 * N), min_eq_left (by omega : d + 1 ≤ N), mul_zero,
        add_zero]
  refine ((summable_min hJ (2 * N)).tsum_le_tsum hterm ((summable_min hJ N).add hsum)).trans ?_
  rw [(summable_min hJ N).tsum_add hsum, (summable_tail hs hN).tsum_mul_left C]
  refine add_le_add_right ?_ _
  refine (mul_le_mul_of_nonneg_left
    (Real.tsum_le_of_sum_range_le (tail_nonneg s N) (sum_tail_le hs hN)) hC).trans_eq ?_
  have : (N : ℝ) ^ s * (N : ℝ) ^ (1 - s) = N := by
    rw [← Real.rpow_add hN', add_sub_cancel, Real.rpow_one]
  calc C * ((N : ℝ) ^ (1 - s) / (s - 1)) =
      N * (A * F) / (s - 1) * ((N : ℝ) ^ s * (N : ℝ) ^ (1 - s)) := by ring
    _ = _ := by rw [this]; ring

/-- The dyadic bound for `Φ`. -/
theorem crossing_le_sum (hJ : Summable J) {f : ℕ → ℝ} {s A : ℝ} (hs : 1 < s) (hA : 0 ≤ A) {i₀ : ℕ}
    (hf : ∀ i ≥ i₀, 0 ≤ f (2 ^ i))
    (h : ∀ i ≥ i₀, ∀ d ≥ 2 ^ i, (J d : ℝ) ≤ A * (((2 ^ i : ℕ) : ℝ) / d) ^ s * f (2 ^ i))
    {k : ℕ} (hk : i₀ ≤ k) :
    crossing J (2 ^ k) ≤ crossing J (2 ^ i₀) + A / (s - 1) * ∑ i ∈ Ico i₀ k, 4 ^ i * f (2 ^ i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have := crossing_double_le hJ hs (N := 2 ^ k) (by positivity) (mul_nonneg hA (hf k hk)) (h k hk)
    rw [sum_Ico_succ_top hk, pow_succ']
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    linarith

/-- Decay of `4 ^ i f (2 ^ i)` relative to `2 ^ m` over `m` dyadic steps. -/
theorem shift_le {f : ℕ → ℝ} {s A : ℝ} {i : ℕ}
    (h : ∀ v ≥ 2 ^ i, f v ≤ A * (((2 ^ i : ℕ) : ℝ) / v) ^ s * f (2 ^ i)) (m : ℕ) :
    4 ^ (i + m) * f (2 ^ (i + m)) ≤ A * (4 * (1 / 2) ^ s) ^ m * (4 ^ i * f (2 ^ i)) := by
  have h₁ := h (2 ^ (i + m)) (Nat.pow_le_pow_right two_pos (by omega))
  have h₂ : ((2 ^ i : ℕ) : ℝ) / ((2 ^ (i + m) : ℕ) : ℝ) = (1 / 2) ^ m := by
    push_cast [pow_add, one_div, inv_pow]
    field_simp
  rw [h₂, ← Real.rpow_pow_comm (by norm_num)] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [pow_add, mul_pow]
  ring

/-- On the set where `J d ≥ c f d`, the value `f M` bounds the rates up to `M` from below. -/
theorem card_of_density {f : ℕ → ℝ} {A s c δ : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hc : 0 < c)
    (hδ : 0 < δ) {u₀ : ℕ} (hf₀ : ∀ u ≥ u₀, 0 ≤ f u)
    (hf : ∀ u ≥ u₀, ∀ v ≥ u, f v ≤ A * ((u : ℝ) / v) ^ s * f u)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * f d ≤ J d}) :
    ∀ᶠ M : ℕ in atTop, δ / 2 * M ≤ #{d ∈ Icc 1 M | c / A * f M ≤ J d} := by
  filter_upwards [hlower,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * u₀ / δ)] with M hM hM'
  have hsub : ({d ∈ Icc 1 M | c * f d ≤ J d} : Finset ℕ) ⊆
      range u₀ ∪ {d ∈ Icc 1 M | c / A * f M ≤ J d} := fun d hd ↦ by
    obtain ⟨hd, hJd⟩ := mem_filter.mp hd
    rcases lt_or_ge d u₀ with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    refine mem_union_right _ (mem_filter.mpr ⟨hd, le_trans ?_ hJd⟩)
    obtain ⟨hd₁, hdM⟩ := mem_Icc.mp hd
    have h₁ : ((d : ℝ) / M) ^ s ≤ 1 := Real.rpow_le_one (by positivity)
      (div_le_one_of_le₀ (Nat.cast_le.mpr hdM) (Nat.cast_nonneg _)) hs
    have h₂ : f M ≤ A * f d := (hf d h M hdM).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA.le h₁) (hf₀ d h))
    calc c / A * f M ≤ c / A * (A * f d) := by gcongr
      _ = c * f d := by field_simp
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h₁
  have h₂ := Nat.cast_le (α := ℝ).mpr h₁
  rw [Nat.cast_add] at h₂
  rw [div_le_iff₀ hδ] at hM'
  linarith

end RegularMajorant

open RegularMajorant RegularLevels

/-- **Regular majorant.** Let `J d ≤ f d` for large `d`, where `f v ≤ A (u / v)^s f u` for large `u`
and all `v ≥ u`, with some `s > 1`. If `J d ≥ c f d` on a set of positive lower density, `c > 0`,
then the condition on the large couplings holds. -/
theorem levelCondition_of_majorant (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {f : ℕ → ℝ} {A s c δ : ℝ}
    (hs : 1 < s) (hf : ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, f v ≤ A * ((u : ℝ) / v) ^ s * f u)
    (hupper : ∀ᶠ d in atTop, (J d : ℝ) ≤ f d) (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * f d ≤ J d}) :
    LevelCondition J := by
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp (hf.and (hupper.and
    ((hheavy.eventually_ge_atTop 1).and (eventually_ge_atTop 1))))
  have hu₁ : 0 < u₀ := (hu₀ u₀ le_rfl).2.2.2
  have hpos (u : ℕ) (hu : u ≥ u₀) : 0 < f u := by
    obtain ⟨-, h₁, h₂, -⟩ := hu₀ u hu
    refine lt_of_lt_of_le ?_ h₁
    by_contra! h
    nlinarith [sq_nonneg (u : ℝ)]
  have hA : 0 < A := by
    have h₁ := (hu₀ u₀ le_rfl).1 u₀ le_rfl
    rw [div_self (Nat.cast_pos.mpr hu₁).ne', Real.one_rpow, mul_one] at h₁
    exact pos_of_mul_pos_left ((hpos u₀ le_rfl).trans_le h₁) (hpos u₀ le_rfl).le
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  have hlower' : ∀ᶠ N : ℕ in atTop, min δ 1 * N ≤ #{d ∈ Icc 1 N | c * f d ≤ J d} :=
    hlower.mono fun N hN ↦ le_trans (by gcongr; exact min_le_left _ _) hN
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((hpow.eventually_ge_atTop u₀).and
    ((hpow.eventually (card_of_density (zero_le_one.trans hs.le) hA hc (lt_min hδ one_pos)
      (fun u hu ↦ (hpos u hu).le) (fun u hu ↦ (hu₀ u hu).1) hlower')).and
    (hpow.eventually (hheavy.eventually_ge_atTop (A / c)))))
  have hF (i : ℕ) (hi : i ≥ i₀) : 0 ≤ 4 ^ i * f (2 ^ i) :=
    mul_nonneg (by positivity) (hpos _ (hi₀ i hi).1).le
  refine levelCondition_of_sum (δ := min δ 1 / 2) (half_pos (lt_min hδ one_pos))
    (by linarith [min_le_right δ 1]) (a := fun i ↦ c / A * f (2 ^ i)) (i₀ := i₀)
    (fun i hi ↦ by simpa using (hi₀ i hi).2.1) (fun i hi ↦ ?_) fun κ hκ ↦ ?_
  · obtain ⟨h₁, -, h₂⟩ := hi₀ i hi
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm i, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hu₀ _ h₁).2.1 (by positivity))
    calc (1 : ℝ) = c / A * (A / c) := by field_simp
      _ ≤ c / A * (4 ^ i * f (2 ^ i)) := by gcongr
      _ = _ := by ring
  set q : ℝ := 4 * (1 / 2) ^ s
  have hq : q / 2 < 1 := by
    have : (1 / 2 : ℝ) ^ s < (1 / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hs
    rw [Real.rpow_one] at this
    simp only [q]
    linarith
  have hq₀ : 0 < q := by positivity
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul
    (A / (s - 1) * A)).eventually_le_const (u := κ * (c / A)) (by simp; positivity)).exists
  refine ⟨m, crossing J (2 ^ i₀) + A / (s - 1) * ∑ i ∈ Ico i₀ (i₀ + m), 4 ^ i * f (2 ^ i),
    Eventually.frequently ((eventually_ge_atTop (i₀ + m)).mono fun k hk ↦ ?_)⟩
  have h₁ := crossing_le_sum hJ hs hA.le (fun i hi ↦ (hpos _ (hi₀ i hi).1).le)
    (fun i hi d hd ↦ (hu₀ d ((hi₀ i hi).1.trans hd)).2.1.trans ((hu₀ _ (hi₀ i hi).1).1 d hd))
    (by omega : i₀ ≤ k)
  have h₂ : ∑ i ∈ Ico i₀ k, 4 ^ i * f (2 ^ i) ≤ ∑ i ∈ Ico i₀ (i₀ + m), 4 ^ i * f (2 ^ i) +
      A * q ^ m * ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * f (2 ^ i) := by
    refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right k.le_succ)
      fun i hi _ ↦ hF i (mem_Ico.mp hi).1).trans ?_
    rw [← sum_Ico_consecutive _ (by omega : i₀ ≤ i₀ + m) (by omega : i₀ + m ≤ k + 1)]
    refine add_le_add_right ?_ _
    have := sum_Ico_add' (fun i ↦ (4 : ℝ) ^ i * f (2 ^ i)) i₀ (k + 1 - m) m
    rw [Nat.sub_add_cancel (by omega : m ≤ k + 1)] at this
    rw [← this, mul_sum]
    exact sum_le_sum fun i hi ↦ shift_le (hu₀ _ (hi₀ i (mem_Ico.mp hi).1).1).1 m
  have h₃ : A / (s - 1) * (A * q ^ m) ≤ κ * (c / A) * 2 ^ m := by
    have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 ^ m)
    rw [div_pow] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h₄ : 0 ≤ ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * f (2 ^ i) :=
    sum_nonneg fun i hi ↦ hF i (mem_Ico.mp hi).1
  have h₅ : ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * (c / A * f (2 ^ i)) =
      c / A * ∑ i ∈ Ico i₀ (k + 1 - m), 4 ^ i * f (2 ^ i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have h₆ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A / (s - 1))
  have h₇ := mul_le_mul_of_nonneg_right h₃ h₄
  rw [h₅]
  linarith

/-- **Regular kernels.** If `J v ≤ A (u / v)^s J u` for large `u` and all `v ≥ u`, with some
`s > 1`, then the condition on the large couplings holds. -/
theorem levelCondition_of_regular (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {A s : ℝ} (hs : 1 < s)
    (hreg : ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, (J v : ℝ) ≤ A * ((u : ℝ) / v) ^ s * J u) :
    LevelCondition J :=
  levelCondition_of_majorant hJ hheavy (f := fun d ↦ J d) (c := 1) (δ := 1) hs hreg
    (.of_forall fun _ ↦ le_rfl) one_pos one_pos (.of_forall fun N ↦ by simp)

end StatMech.Excess
