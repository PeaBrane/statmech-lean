module

public import StatMech.Potts.Cubic.Sparse.Green

/-!
# Sums of return probabilities in low dimension

The heat bound is summed by telescoping. In dimension three the terms are of order `l ^ (-3 / 2)`,
so sums from `a` on are of order `a ^ (-1 / 2)`. From dimension four on they are of order
`l ^ (-2)`. The first few terms use pairings.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse

open Walk

theorem sum_le_of_telescope {f G : ℕ → ℝ} {a : ℕ} (h : ∀ l, a ≤ l → f l ≤ G l - G (l + 1))
    (hG : ∀ l, 0 ≤ G l) (b : ℕ) : ∑ l ∈ Ico a b, f l ≤ G a := by
  rcases le_total b a with hb | hb
  · rw [Ico_eq_empty_of_le hb, sum_empty]
    exact hG a
  · suffices ∑ l ∈ Ico a b, f l ≤ G a - G b by linarith [hG b]
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [sum_Ico_succ_top hb]
      linarith [h b hb]

/-! ### Dimension three -/

theorem ret_three_le {l : ℕ} (hl : 0 < l) : ret 3 l ≤ 0.4593 / (l * √l) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l : ℝ) := Real.sqrt_pos.mpr hl'
  have h := ret_le_gauss (d := 3) (by norm_num) hl
  push_cast at h
  have hy : √(3 / (8 * (l : ℝ))) ≤ 0.61239 / √l := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hl'.le, div_le_div_iff₀ (by positivity) hl']
    nlinarith
  have hy2 : √(3 / (8 * (l : ℝ))) ^ 2 = 3 / (8 * l) := Real.sq_sqrt (by positivity)
  calc ret 3 l ≤ 2 * (√(3 / (8 * (l : ℝ))) ^ 2 * √(3 / (8 * (l : ℝ)))) := by
        refine h.trans (le_of_eq ?_)
        ring
    _ ≤ 2 * (3 / (8 * l) * (0.61239 / √l)) := by rw [hy2]; gcongr
    _ = 0.4592925 / (l * √l) := by field_simp; norm_num
    _ ≤ _ := by gcongr; norm_num

theorem sum_ret_three_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ∑ l ∈ Ico a b, ret 3 l ≤ 0.9186 / √((a : ℝ) - 1) := by
  refine sum_le_of_telescope (G := fun l : ℕ ↦ 0.9186 / √((l : ℝ) - 1)) (fun l hl ↦ ?_)
    (fun l ↦ by positivity) b
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast ha.trans hl
  refine (ret_three_le (by omega)).trans ?_
  push_cast
  rw [add_sub_cancel_right]
  set u := √((l : ℝ) - 1) with hu
  set v := √(l : ℝ) with hv
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu2 : u ^ 2 = l - 1 := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = l := Real.sq_sqrt (by linarith)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have h1 : 1 / (2 * v ^ 3) ≤ 1 / u - 1 / v := by
    have h2 : 1 / u - 1 / v = 1 / (u * v * (u + v)) := by
      have h3 : (v - u) * (v + u) = 1 := by nlinarith
      rw [div_sub_div _ _ hu0.ne' hv0.ne', div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (u * v) * h3
    rw [h2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : u * v ≤ v * v := mul_le_mul_of_nonneg_right huv hv0.le
    calc u * v * (u + v) ≤ v * v * (v + v) := by gcongr
      _ = 2 * v ^ 3 := by ring
  calc 0.4593 / (l * v) = 0.9186 * (1 / (2 * v ^ 3)) := by
        rw [← hv2]; field_simp; norm_num
    _ ≤ 0.9186 * (1 / u - 1 / v) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = _ := by ring

theorem ret_one_le (d : ℕ) : ret d 1 ≤ 1 / (2 * d) := by
  have h := ret_le_pairing d 1
  norm_num [Nat.doubleFactorial] at h
  simpa using h

/-- All returns in dimension three. -/
theorem sum_ret_three (b : ℕ) : ∑ l ∈ Ico 1 b, ret 3 l ≤ 1.0853 := by
  have hsub : Ico 1 b ⊆ {1} ∪ Ico 2 b := by
    intro l
    simp only [mem_Ico, mem_union, mem_singleton]
    omega
  refine (sum_le_of_cover (Walk.ret_nonneg 3) hsub).trans ?_
  rw [sum_singleton]
  have h1 := ret_one_le 3
  have h2 := sum_ret_three_le le_rfl b
  norm_num at h1 h2 ⊢
  linarith

/-! ### Dimension at least four -/

theorem ret_le_inv_sq {d l : ℕ} (hd : 4 ≤ d) (hl : 0 < l) (hdl : d ≤ 8 * l) :
    ret d l ≤ (d : ℝ) ^ 2 / 32 * ((l : ℝ) ^ 2)⁻¹ := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hy0 : 0 ≤ √((d : ℝ) / (8 * l)) := Real.sqrt_nonneg _
  have hy1 : √((d : ℝ) / (8 * l)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    exact_mod_cast hdl
  have hy2 : √((d : ℝ) / (8 * l)) ^ 2 = d / (8 * l) := Real.sq_sqrt (by positivity)
  calc ret d l ≤ 2 * √((d : ℝ) / (8 * l)) ^ d := ret_le_gauss (by omega) hl
    _ ≤ 2 * √((d : ℝ) / (8 * l)) ^ (2 * 2) := by
        gcongr 2 * ?_
        exact pow_le_pow_of_le_one hy0 hy1 hd
    _ = _ := by rw [pow_mul, hy2]; field_simp; norm_num

theorem ret_le_inv_sq_late {d l : ℕ} (hd : 4 ≤ d) (hdl : d ≤ l) :
    ret d l ≤ (d : ℝ) ^ 2 / 32 * 0.354 ^ (d - 4) * ((l : ℝ) ^ 2)⁻¹ := by
  have hl : 0 < l := by omega
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hdl' : (d : ℝ) ≤ l := by exact_mod_cast hdl
  have hy0 : 0 ≤ √((d : ℝ) / (8 * l)) := Real.sqrt_nonneg _
  have hy1 : √((d : ℝ) / (8 * l)) ≤ 0.354 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hy2 : √((d : ℝ) / (8 * l)) ^ 2 = d / (8 * l) := Real.sq_sqrt (by positivity)
  calc ret d l ≤ 2 * √((d : ℝ) / (8 * l)) ^ d := ret_le_gauss (by omega) hl
    _ = 2 * (√((d : ℝ) / (8 * l)) ^ (2 * 2) * √((d : ℝ) / (8 * l)) ^ (d - 4)) := by
        rw [← pow_add, show 2 * 2 + (d - 4) = d by omega]
    _ ≤ 2 * (√((d : ℝ) / (8 * l)) ^ (2 * 2) * 0.354 ^ (d - 4)) := by gcongr
    _ = _ := by rw [pow_mul, hy2]; field_simp; norm_num

theorem sum_inv_sq_le {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ∑ l ∈ Ico a b, c * ((l : ℝ) ^ 2)⁻¹ ≤ c / ((a : ℝ) - 1) := by
  have hpos (l : ℕ) : 0 ≤ c / ((l : ℝ) - 1) ∨ l = 0 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exact .inr h
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      exact .inl (div_nonneg hc (by linarith))
  let G : ℕ → ℝ := fun l ↦ if l = 0 then 0 else c / ((l : ℝ) - 1)
  have h := sum_le_of_telescope (f := fun l : ℕ ↦ c * ((l : ℝ) ^ 2)⁻¹) (G := G) (a := a)
    (fun l hl ↦ ?_) (fun l ↦ ?_) b
  · simpa [G, show a ≠ 0 by omega] using h
  · have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast ha.trans hl
    have h1 : (0 : ℝ) < l - 1 := by linarith
    have h0 : (0 : ℝ) < l := by linarith
    simp only [G, show l ≠ 0 by omega, Nat.succ_ne_zero, ite_false]
    push_cast
    rw [add_sub_cancel_right, div_sub_div _ _ h1.ne' h0.ne', ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hc h0.le]
  · simp only [G]
    split_ifs with h0
    · exact le_rfl
    · exact (hpos l).resolve_right h0

/-- Late returns in dimension at least four. -/
theorem sum_ret_late_le {d a : ℕ} (hd : 4 ≤ d) (ha : 2 ≤ a) (hda : d ≤ 8 * a) (b : ℕ) :
    ∑ l ∈ Ico a b, ret d l ≤ (d : ℝ) ^ 2 / 32 / ((a : ℝ) - 1) := by
  refine (sum_le_sum fun l hl ↦ ?_).trans (sum_inv_sq_le (by positivity) ha b)
  have := (mem_Ico.mp hl).1
  exact ret_le_inv_sq hd (by omega) (by omega)

/-- All returns in dimension at least four, before numbers are inserted. -/
theorem sum_ret_four_le {d : ℕ} (hd : 4 ≤ d) (b : ℕ) :
    ∑ l ∈ Ico 1 b, ret d l ≤ 1 / (2 * d) + 3 / (2 * d) ^ 2 + 15 / (2 * d) ^ 3 +
      (d - 4) * (105 / (2 * d) ^ 4) + (d : ℝ) ^ 2 / 32 * 0.354 ^ (d - 4) / (d - 1) := by
  have hsub : Ico 1 b ⊆ ({1, 2, 3} ∪ Ico 4 d) ∪ Ico d b := by
    intro l
    simp only [mem_Ico, mem_union, mem_insert, mem_singleton]
    omega
  have h2 := ret_le_pairing d 2
  have h3 := ret_le_pairing d 3
  have h4 := ret_le_pairing d 4
  norm_num [Nat.doubleFactorial] at h2 h3 h4
  have h1 := ret_one_le d
  refine (sum_le_of_cover (Walk.ret_nonneg d) hsub).trans (add_le_add ?_ ?_)
  · refine (sum_le_of_cover (Walk.ret_nonneg d) (Subset.refl _)).trans (add_le_add ?_ ?_)
    · rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
      linarith
    · refine (sum_le_card_nsmul _ _ ((105 : ℝ) / (2 * d) ^ 4) fun l hl ↦
        (ret_antitone d (mem_Ico.mp hl).1).trans h4).trans (le_of_eq ?_)
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd]
      norm_num
  · refine (sum_le_sum fun l hl ↦ ret_le_inv_sq_late hd (mem_Ico.mp hl).1).trans ?_
    exact sum_inv_sq_le (by positivity) (by omega) b

theorem sum_ret_low {d : ℕ} (hd : 4 ≤ d) (hd9 : d ≤ 9) (b : ℕ) :
    ∑ l ∈ Ico 1 b, ret d l ≤ 1.472 / d := by
  refine (sum_ret_four_le hd b).trans ?_
  interval_cases d <;> norm_num

theorem sum_ret_high {d : ℕ} (hd : 10 ≤ d) (hd99 : d ≤ 99) (b : ℕ) :
    ∑ l ∈ Ico 1 b, ret d l ≤ 0.641 / d := by
  refine (sum_ret_four_le (by omega) b).trans ?_
  interval_cases d <;> norm_num

end StatMech.Cubic.Sparse
