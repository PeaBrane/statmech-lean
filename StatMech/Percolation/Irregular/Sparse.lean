module

public import StatMech.Percolation.Irregular.General
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Sums over the couplings: polylogarithmic couplings and sparse distances

* `eventually_crossing_le`: if `d² K d` is at most a power of `log d`, then `Φ(N)` is at most a
  power of `log N`.
* `sum_rpow_le`: a sum of negative powers over a set of distances that at least double is at most a
  multiple of its first term.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel

variable {K : ℕ → ℝ≥0} {N : ℕ}

/-- The part of `Φ(N)` from the distances up to `N`, and the rest. -/
theorem crossing_eq (hK : Summable K) (N : ℕ) : crossing K N =
    ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * K (d + 1) + longPart K N N := by
  rw [longPart, crossing, ← (summable_min hK N).sum_add_tsum_nat_add N,
    ← (summable_long hK N N).sum_add_tsum_nat_add (N + 1)]
  have h₁ : ∑ d ∈ range (N + 1), (if N < d then ((min d N : ℕ) : ℝ) * K d else 0) = 0 :=
    sum_eq_zero fun d hd ↦ ite_eq_right (by have := mem_range.mp hd; omega)
  rw [h₁, zero_add]
  congr 1
  · refine sum_congr rfl fun d hd ↦ ?_
    rw [min_eq_left (by have := mem_range.mp hd; omega)]
  · refine tsum_congr fun d ↦ ?_
    rw [ite_eq_left (by omega), add_assoc]

/-! ### Polylogarithmic couplings -/

/-- The tail of the sum of `1 / (d √d)`. -/
theorem sum_mul_sqrt_le (hN : 0 < N) (n : ℕ) :
    ∑ d ∈ range n, (if N < d then 1 / ((d : ℝ) * √d) else 0) ≤ 2 / √N := by
  have hstep {d : ℕ} (hd : 0 < d) :
      1 / (((d + 1 : ℕ) : ℝ) * √(d + 1 : ℕ)) ≤ 2 / √d - 2 / √(d + 1 : ℕ) := by
    set x := √(d : ℝ) with hx
    set y := √((d + 1 : ℕ) : ℝ) with hy
    have hx₀ : 0 < x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hy₀ : 0 < y := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d))
    have hx₂ : x ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hy₂ : y ^ 2 = (d + 1 : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hxy : x ≤ y := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h₁ : (y - x) * (y + x) = 1 := by
      have : y ^ 2 - x ^ 2 = 1 := by rw [hx₂, hy₂]; push_cast; ring
      linear_combination this
    rw [← hy₂, div_sub_div _ _ hx₀.ne' hy₀.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : 1 ≤ (y - x) * (2 * y) := by
      rw [← h₁]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h₃ : y * y ≤ (y - x) * (2 * y) * (y * y) := le_mul_of_one_le_left (by positivity) h₂
    have h₄ : x * y ≤ y * y := mul_le_mul_of_nonneg_right hxy hy₀.le
    linear_combination h₃ + h₄
  have key (n : ℕ) : ∑ d ∈ range (N + 1 + n), (if N < d then 1 / ((d : ℝ) * √d) else 0) ≤
      2 / √N - 2 / √(N + n : ℕ) := by
    induction n with
    | zero =>
      rw [add_zero, add_zero, sub_self]
      exact (sum_eq_zero fun d hd ↦ ite_eq_right (by have := mem_range.mp hd; omega)).le
    | succ n ih =>
      rw [← add_assoc, sum_range_succ, ite_eq_left (by omega), show N + 1 + n = N + n + 1 by ring]
      rw [show N + 1 + n = N + n + 1 by ring] at ih
      have := hstep (d := N + n) (by omega)
      rw [← add_assoc]
      linarith
  have hnn (d : ℕ) : 0 ≤ if N < d then 1 / ((d : ℝ) * √d) else 0 := by split_ifs <;> positivity
  have h₁ : range n ⊆ range (N + 1 + n) := range_subset_range.mpr (by omega)
  refine (sum_le_sum_of_subset_of_nonneg h₁ fun d _ _ ↦ hnn d).trans ((key n).trans ?_)
  have : 0 ≤ 2 / √((N + n : ℕ) : ℝ) := by positivity
  linarith

/-- If `d² K d` is at most a power of `log d`, then `Φ(N)` is at most a power of `log N`. -/
theorem eventually_crossing_le (hK : Summable K) {C : ℝ}
    (h : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 * K d ≤ Real.log d ^ C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ N : ℕ in atTop, crossing K N ≤ Real.log N ^ c := by
  set c := max C 1 with hc
  have hc₁ : 1 ≤ c := le_max_right _ _
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (h.and (hlog.eventually_ge_atTop 1))
  have hK' (d : ℕ) (hd : d₀ ≤ d) : (d : ℝ) ^ 2 * K d ≤ Real.log d ^ c :=
    (hd₀ d hd).1.trans (Real.rpow_le_rpow_of_exponent_le (hd₀ d hd).2 (le_max_left _ _))
  set A := ∑ d ∈ range d₀, ((d + 1 : ℕ) : ℝ) * K (d + 1) with hA
  have hA₀ : 0 ≤ A := sum_nonneg fun d _ ↦ by positivity
  refine ⟨c + 2, by linarith, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop (A + 4), eventually_ge_atTop (max d₀ 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp (1 / (2 * c))⁻¹)]
    with N hN₁ hN₂ hN₃
  have hN₁ : A + 4 ≤ Real.log N := hN₁
  obtain ⟨hN₄, hN₅⟩ := max_le_iff.mp hN₂
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN₅
  set x := Real.log N with hx
  have hx₁ : 1 ≤ x := by linarith
  have hxc : 0 < x ^ c := by positivity
  have hxc₁ : 1 ≤ x ^ c := Real.one_le_rpow hx₁ (by linarith)
  -- The short distances.
  have hshort : ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) * K (d + 1) ≤ A + x ^ c * (1 + x) := by
    have h₁ (d : ℕ) (hd : d ∈ range N) : ((d + 1 : ℕ) : ℝ) * K (d + 1) ≤
        (if d < d₀ then ((d + 1 : ℕ) : ℝ) * K (d + 1) else 0) +
          x ^ c * (((d + 1 : ℕ) : ℝ))⁻¹ := by
      split_ifs with hdd
      · exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have h₂ := hK' (d + 1) (by omega)
        have h₃ : Real.log (d + 1 : ℕ) ≤ x :=
          Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hd))
        have h₄ := Real.rpow_le_rpow (Real.log_natCast_nonneg _) h₃ (show 0 ≤ c by linarith)
        linarith
    refine (sum_le_sum h₁).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hxc.le)
    · rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_range.mpr (mem_filter.mp hd).2)
        fun d _ _ ↦ by positivity
    · have h₂ := harmonic_le_one_add_log N
      unfold harmonic at h₂
      push_cast at h₂ ⊢
      exact h₂
  -- The long distances.
  have hlong : longPart K N N ≤ 2 * x ^ c := by
    refine Real.tsum_le_of_sum_range_le (fun d ↦ by split_ifs <;> positivity) fun n ↦ ?_
    have h₁ (d : ℕ) : (if N < d then ((min d N : ℕ) : ℝ) * K d else 0) ≤
        √N * x ^ c * if N < d then 1 / ((d : ℝ) * √d) else 0 := by
      split_ifs with hd
      swap
      · rw [mul_zero]
      have hd₁ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hNd : (N : ℝ) ≤ d := Nat.cast_le.mpr hd.le
      have hs : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd₁
      have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN₀
      have h₂ : Real.log d ^ c * √N ≤ x ^ c * √d := by
        have h₃ := Real.log_div_self_rpow_antitoneOn (a := 1 / (2 * c)) (by positivity)
          (Set.mem_Ici.mpr hN₃) (Set.mem_Ici.mpr (hN₃.trans hNd)) hNd
        simp only at h₃
        have h₄ := Real.rpow_le_rpow (div_nonneg (Real.log_natCast_nonneg d) (by positivity)) h₃
          (show 0 ≤ c by linarith)
        rw [Real.div_rpow (Real.log_natCast_nonneg d) (by positivity),
          Real.div_rpow (by linarith) (by positivity), ← Real.rpow_mul hd₁.le,
          ← Real.rpow_mul hN₀.le, show 1 / (2 * c) * c = 1 / 2 by field_simp,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_le_div_iff₀ hs hsN] at h₄
        exact h₄
      have h₃ := hK' d (by omega)
      have h₄ : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN₀.le
      have h₅ : √(d : ℝ) * √d = d := Real.mul_self_sqrt hd₁.le
      rw [min_eq_right hd.le, mul_one_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hs
      calc (N : ℝ) * K d * (d * √d) * √d = N * ((d : ℝ) ^ 2 * K d) := by
            linear_combination (N : ℝ) * K d * d * h₅
        _ ≤ N * Real.log d ^ c := mul_le_mul_of_nonneg_left h₃ hN₀.le
        _ = √N * (Real.log d ^ c * √N) := by linear_combination -(Real.log d ^ c) * h₄
        _ ≤ √N * (x ^ c * √d) := mul_le_mul_of_nonneg_left h₂ hsN.le
        _ = √N * x ^ c * √d := by ring
    refine (sum_le_sum fun d _ ↦ h₁ d).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sqrt_le hN₅ n) (by positivity)).trans_eq ?_
    field_simp
  rw [crossing_eq hK]
  refine (add_le_add hshort hlong).trans ?_
  rw [Real.rpow_add (by linarith), Real.rpow_two]
  have h₁ : A ≤ x ^ c * A := le_mul_of_one_le_left hA₀ hxc₁
  have h₂ : A + 3 + x ≤ x ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ hxc.le
  linarith

/-! ### Distances that at least double -/

/-- Every element of `F` is at least twice as large as all the smaller elements. -/
def Doubling (F : Finset ℕ) : Prop := ∀ m ∈ F, ∀ n ∈ F, m < n → 2 * m ≤ n

theorem Doubling.injOn {F : Finset ℕ} (h : Doubling F) (h₁ : ∀ n ∈ F, 1 ≤ n) :
    Set.InjOn (Nat.log 2) (F : Set ℕ) := by
  have key {m n : ℕ} (hm : m ∈ F) (hn : n ∈ F) (hmn : m < n) : Nat.log 2 m < Nat.log 2 n := by
    have h₂ := Nat.log_mono_right (b := 2) (h m hm n hn hmn)
    rw [mul_comm, Nat.log_mul_base one_lt_two (by have := h₁ m hm; omega)] at h₂
    exact h₂
  intro m hm n hn hmn
  rcases lt_trichotomy m n with h₂ | h₂ | h₂
  · exact absurd hmn (key hm hn h₂).ne
  · exact h₂
  · exact absurd hmn (key hn hm h₂).ne'

theorem Doubling.card_le {F : Finset ℕ} (h : Doubling F) (h₁ : ∀ n ∈ F, 1 ≤ n) {D : ℕ}
    (hD : ∀ n ∈ F, n ≤ D) : #F ≤ Chain.lg D := by
  rw [← card_image_of_injOn (h.injOn h₁), Chain.lg, ← card_range (Nat.log 2 D + 1)]
  refine card_le_card fun k hk ↦ ?_
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hD n hn)))

/-- A sum of negative powers over distances that at least double. -/
theorem sum_rpow_le {F : Finset ℕ} (h : Doubling F) {M : ℕ} (hM : 1 ≤ M) (hF : ∀ n ∈ F, M ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) : ∑ n ∈ F, (n : ℝ) ^ (-ρ) ≤
      2 ^ ρ / (1 - (2 : ℝ) ^ (-ρ)) * (M : ℝ) ^ (-ρ) := by
  set r : ℝ := (2 : ℝ) ^ (-ρ) with hr
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow (k : ℕ) : r ^ k = ((2 : ℝ) ^ k) ^ (-ρ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, mul_comm]
  have h₁ : ∀ n ∈ F, 1 ≤ n := fun n hn ↦ hM.trans (hF n hn)
  set L := Nat.log 2 M with hL
  obtain ⟨U, hU⟩ : ∃ U, ∀ n ∈ F, Nat.log 2 n < U :=
    ⟨F.sup (Nat.log 2) + 1, fun n hn ↦ Nat.lt_succ_of_le (le_sup (f := Nat.log 2) hn)⟩
  calc ∑ n ∈ F, (n : ℝ) ^ (-ρ) ≤ ∑ n ∈ F, r ^ Nat.log 2 n := sum_le_sum fun n hn ↦ by
        rw [hpow]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        exact_mod_cast Nat.pow_log_le_self 2 (by have := h₁ n hn; omega)
    _ = ∑ k ∈ F.image (Nat.log 2), r ^ k := (sum_image (h.injOn h₁)).symm
    _ ≤ ∑ k ∈ Ico L U, r ^ k := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by positivity
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        exact mem_Ico.mpr ⟨Nat.log_mono_right (hF n hn), hU n hn⟩
    _ ≤ r ^ L / (1 - r) := geom_sum_Ico_le_of_lt_one hr₀.le hr₁
    _ ≤ 2 ^ ρ * (M : ℝ) ^ (-ρ) / (1 - r) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have h₂ : (M : ℝ) / 2 ≤ 2 ^ L := by
          have : (M : ℝ) ≤ 2 ^ (L + 1) := by
            exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two M).le
          rw [pow_succ] at this
          linarith
        have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        rw [hpow]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (by linarith)).trans_eq ?_
        rw [Real.div_rpow hM'.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    _ = _ := by ring

end Travel
end StatMech.Excess
