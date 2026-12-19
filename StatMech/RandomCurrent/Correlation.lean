module

public import StatMech.RandomCurrent.Switching

/-! The normalized switching identity for nested graphs, including Griffiths' inequality
and the exact discrepancy between the inner and outer two-point functions. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (I : Finset E)

def law (J : E → ℝ) (I : Finset E) (b : E → Bool) : ℝ :=
  sector G J I 0 0 b / (Z G (mask I J) 0 * Z G J 0)

omit [Fintype E] in
include hJ in
theorem mask_nonneg (e : E) : 0 ≤ mask I J e := by
  unfold mask
  split
  · exact hJ e
  · exact le_rfl

include hJ in
theorem norm_pos : 0 < Z G (mask I J) 0 * Z G J 0 :=
  mul_pos (Z_zero_pos G (mask_nonneg hJ I)) (Z_zero_pos G hJ)

include hJ in
theorem law_nonneg (b : E → Bool) : 0 ≤ law G J I b :=
  div_nonneg (sector_nonneg G hJ I 0 0 b) (norm_pos G hJ I).le

include hJ in
theorem sum_law : ∑ b, law G J I b = 1 := by
  simp only [law, div_eq_mul_inv]
  rw [← sum_mul, sum_sector, mul_inv_cancel₀ (norm_pos G hJ I).ne']

include hJ in
theorem corr_nonneg (a : (V → Bit) → Bit) : 0 ≤ corr G J a :=
  div_nonneg (Z_nonneg G hJ a) (Z_zero_pos G hJ).le

include hJ in
theorem corr_zero : corr G J 0 = 1 := div_self (Z_zero_pos G hJ).ne'

include hJ in
/-- Second Griffiths inequality with an arbitrary subgraph in the first factor. -/
theorem corr_mul_le (a c : (V → Bit) → Bit) :
    corr G (mask I J) a * corr G J c ≤ corr G J (c + a) := by
  unfold corr
  rw [div_mul_div_comm, ← sum_sector G J I a c, ← one_mul (Z G J (c + a) / _),
    ← div_self (Z_zero_pos G (mask_nonneg hJ I)).ne', div_mul_div_comm, ← sum_sector G J I 0 (c + a)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (norm_pos G hJ I).le
  rw [sector_eq_ite]
  split
  · exact le_rfl
  · exact sector_nonneg G hJ I _ _ _

@[simp] theorem mask_univ (J : E → ℝ) : mask univ J = J := by
  funext e
  simp [mask]

include hJ in
theorem corr_mono_mask (a : (V → Bit) → Bit) :
    corr G (mask I J) a ≤ corr G J a := by
  simpa only [corr_zero G hJ, mul_one, zero_add] using corr_mul_le G hJ I a 0

include hJ in
theorem corr_le_one (a : (V → Bit) → Bit) : corr G J a ≤ 1 := by
  have haa : a + a = 0 := funext fun σ => bit_add_self (a σ)
  have h := corr_mul_le G hJ univ a a
  rw [mask_univ, haa, corr_zero G hJ] at h
  by_contra! h'
  exact (lt_of_lt_of_le h' (le_mul_of_one_le_right (corr_nonneg G hJ a) h'.le)).not_ge h

/-- ADCS (3.1) in finite volume, with equality before taking a limit. -/
theorem sum_law_linked (J : E → ℝ) (I : Finset E) (x y : V) :
    (∑ b, if G.Linked (bonds I b) x y then law G J I b else 0) =
      corr G (mask I J) (pair x y) * corr G J (pair x y) := by
  unfold corr law
  rw [div_mul_div_comm, ← sum_sector G J I (pair x y) (pair x y), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [sector_pair_eq_ite, pair_add_self]
  split <;> simp [div_eq_mul_inv]

include hJ in
theorem sum_law_linked_le (x y : V) :
    (∑ b, if G.Linked (bonds I b) x y then law G J I b else 0) ≤
      corr G (mask I J) (pair x y) := by
  rw [sum_law_linked]
  exact mul_le_of_le_one_right (corr_nonneg G (mask_nonneg hJ I) _) (corr_le_one G hJ _)

include hJ in
theorem corr_gap (x y : V) :
    corr G J (pair x y) - corr G (mask I J) (pair x y) =
      (∑ b, if G.Linked (bonds I b) x y then 0 else sector G J I 0 (pair x y) b) /
        (Z G (mask I J) 0 * Z G J 0) := by
  unfold corr
  rw [← one_mul (Z G J (pair x y) / _), ← div_self (Z_zero_pos G (mask_nonneg hJ I)).ne',
    ← mul_one (Z G (mask I J) (pair x y) / _), ← div_self (Z_zero_pos G hJ).ne',
    div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sum_sector, ← sum_sector, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [sector_pair_eq_ite, zero_add]
  split <;> simp

end StatMech.RandomCurrent
