module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Near-middle reflection of a word

Mark one cell label by `true`. Two adjacent cuts near the middle cannot both have small
discrepancy in its count. For one of them the drop in impurity pays for the increase in
length times log length, with both reflected words weighted by one half.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

/-- Retain the prefix and append its reflection. -/
def left (w : List Bool) (j : ℕ) : List Bool := w.take j ++ (w.take j).reverse

/-- Retain the suffix and prepend its reflection. -/
def right (w : List Bool) (j : ℕ) : List Bool := (w.drop j).reverse ++ w.drop j

/-- The word length times a weighted sum of label variance and log length. -/
def potential (a b : ℝ) (w : List Bool) : ℝ :=
  let m : ℝ := w.length
  let t : ℝ := w.count true
  a * (t * (m - t) / m) + b * (m * Real.log m)

private theorem near_middle {w : List Bool} {η : ℝ} (hη : 0 < η)
    (ht : η * w.length < (w.count true : ℝ))
    (hf : η * w.length < (w.length : ℝ) - w.count true) :
    ∃ j : ℕ, 0 < j ∧ j < w.length ∧ |2 * (j : ℝ) - w.length| ≤ 2 ∧
      η / 2 ≤ |((w.take j).count true : ℝ) - j * ((w.count true : ℝ) / w.length)| := by
  have hm : 0 < (w.length : ℝ) := by
    linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) w.length)]
  let p := (w.count true : ℝ) / w.length
  have hp : η < p := (lt_div_iff₀ hm).mpr ht
  have hq : p < 1 - η := (div_lt_iff₀ hm).mpr (by linarith)
  let d (j : ℕ) := ((w.take j).count true : ℝ) - j * p
  let i := w.length / 2
  have hi : i < w.length := by
    have : 0 < w.length := by exact_mod_cast hm
    omega
  obtain ⟨j, hj, hd⟩ : ∃ j : ℕ, (j = i ∨ j = i + 1) ∧ η / 2 ≤ |d j| := by
    by_cases h : η / 2 ≤ |d i|
    · exact ⟨i, Or.inl rfl, h⟩
    refine ⟨i + 1, Or.inr rfl, ?_⟩
    have step : d (i + 1) = d i - p ∨ d (i + 1) = d i + (1 - p) := by
      dsimp only [d]
      rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]
      cases w[i] <;> simp <;> [left; right] <;> ring
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (lt_of_not_ge h)
    by_contra! h'
    obtain ⟨h₃, h₄⟩ := abs_lt.mp h'
    rcases step with s | s <;> linarith
  have hzero : d 0 = 0 := by simp [d]
  have hend : d w.length = 0 := by simp [d, p, mul_div_cancel₀ _ hm.ne']
  have hj₀ : j ≠ 0 := by
    intro he
    rw [he, hzero, abs_zero] at hd
    linarith
  have hj₁ : j ≠ w.length := by
    intro he
    rw [he, hend, abs_zero] at hd
    linarith
  refine ⟨j, by omega, by omega, abs_le.mpr ⟨?_, ?_⟩, hd⟩
  · have h : (w.length : ℝ) ≤ 2 * (j : ℝ) + 2 := by
      exact_mod_cast (show w.length ≤ 2 * j + 2 by omega)
    linarith
  · have h : 2 * (j : ℝ) ≤ w.length + 2 := by
      exact_mod_cast (show 2 * j ≤ w.length + 2 by omega)
    linarith

private theorem impurity_drop {j m u t η : ℝ} (hj : 0 < j) (hjm : j < m) (hη : 0 < η)
    (hd : η / 2 ≤ |u - j * (t / m)|) :
    (2 * u * (2 * j - 2 * u) / (2 * j) +
      2 * (t - u) * (2 * (m - j) - 2 * (t - u)) / (2 * (m - j))) / 2 ≤
      t * (m - t) / m - (η / 2) ^ 2 / m := by
  have hm := hj.trans hjm
  have hk := sub_pos.mpr hjm
  let d := u - j * (t / m)
  have hs : (η / 2) ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos (half_pos hη)]; exact hd)
  calc
    _ = t * (m - t) / m - (d ^ 2 / j + d ^ 2 / (m - j)) := by
      dsimp only [d]
      field_simp
      ring
    _ ≤ _ := by
      apply sub_le_sub_left
      exact (div_le_div_of_nonneg_right hs hm.le).trans
        ((div_le_div_of_nonneg_left (sq_nonneg d) hj hjm.le).trans
          (le_add_of_nonneg_right (div_nonneg (sq_nonneg d) hk.le)))

private theorem length_cost {j m : ℝ} (hj : 0 < j) (hjm : j < m) (hc : |2 * j - m| ≤ 2) :
    (2 * j * Real.log (2 * j) + 2 * (m - j) * Real.log (2 * (m - j))) / 2 ≤
      m * Real.log m + 4 / m := by
  have hm := hj.trans hjm
  have hk := sub_pos.mpr hjm
  have hleft := mul_pos two_pos hj
  have hright := mul_pos two_pos hk
  calc
    _ = m * Real.log m + (j * Real.log (2 * j / m) +
        (m - j) * Real.log (2 * (m - j) / m)) := by
      rw [Real.log_div hleft.ne' hm.ne', Real.log_div hright.ne' hm.ne']
      ring
    _ ≤ m * Real.log m + (j * (2 * j / m - 1) + (m - j) * (2 * (m - j) / m - 1)) :=
      add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hleft hm)) hj.le)
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hright hm)) hk.le))
    _ = m * Real.log m + (2 * j - m) ^ 2 / m := by field_simp; ring
    _ ≤ _ := by
      have hsq : (2 * j - m) ^ 2 ≤ 2 ^ 2 := sq_le_sq.mpr (by simpa using hc)
      norm_num at hsq
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hsq hm.le)

/-- If both frequencies exceed `η`, an interior cut decreases the average potential by at
least `a * η ^ 2 / (8 * w.length)` when the log length term has sufficiently small weight. -/
theorem potential_step {w : List Bool} {a b η : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hη : 0 < η)
    (hs : 32 * b ≤ a * η ^ 2) (ht : η * w.length < (w.count true : ℝ))
    (hf : η * w.length < (w.length : ℝ) - w.count true) :
    ∃ j : ℕ, 0 < j ∧ j < w.length ∧
      (potential a b (left w j) + potential a b (right w j)) / 2 ≤
        potential a b w - a * η ^ 2 / (8 * w.length) := by
  obtain ⟨j, hj, hjm, hc, hd⟩ := near_middle hη ht hf
  refine ⟨j, hj, hjm, ?_⟩
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjm' : (j : ℝ) < w.length := by exact_mod_cast hjm
  have hm := hj'.trans hjm'
  have hdrop : ((w.drop j).count true : ℝ) = w.count true - ((w.take j).count true : ℝ) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← Nat.cast_add, ← List.count_append, List.take_append_drop]
  have hnet : b * (4 / w.length) + a * η ^ 2 / (8 * w.length) ≤
      a * ((η / 2) ^ 2 / w.length) := by
    field_simp
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (impurity_drop hj' hjm' hη hd) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (length_cost hj' hjm' hc) hb
  simp only [potential, left, right, List.length_append, List.length_reverse, List.count_append,
    List.count_reverse, List.length_take_of_le hjm.le, List.length_drop, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub hjm.le, hdrop, ← two_mul]
  linarith only [h₁, h₂, hnet]

end StatMech.Tiles.Fold
