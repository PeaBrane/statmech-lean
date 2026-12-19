module

public import StatMech.RandomCurrent.GreenOrtho
public import StatMech.RandomCurrent.GreenWaves
public import StatMech.RandomCurrent.TorusCalc

/-! The periodic Green operator in ADCS (3.13)–(3.14). The reciprocal of the
dispersion vanishes at the constant mode, hence the subtraction of the uniform mass. -/
@[expose] public section
noncomputable section
open Finset
open scoped Real RealInnerProductSpace
namespace StatMech.RandomCurrent.Torus
open Box NearestNeighbor

theorem lap_sum {N : ℕ} [NeZero N] {α : Type*} (s : Finset α)
    (f : α → Vertex N → ℝ) (x : Vertex N) :
    lap (fun z => ∑ a ∈ s, f a z) x = ∑ a ∈ s, lap (f a) x := by
  simp only [lap, mul_sum, ← sum_sub_distrib]
  exact sum_comm

private theorem lap_mul_right {N : ℕ} [NeZero N] (f : Vertex N → ℝ) (a : ℝ) (x : Vertex N) :
    lap (fun z => f z * a) x = lap f x * a := by
  simp only [lap, sum_mul, sub_mul, mul_assoc]

variable {n : ℕ} [NeZero n]

/-- The Green function on the torus of side length `2n`, with pole at `y`. -/
def g (y x : Vertex (2 * n)) : ℝ := greenSum n (coord x - coord y)

omit [NeZero n] in
private theorem mode_zero : mode n (0 : Fin 3 → ℤ) = 0 := by
  ext i
  simp [mode]

theorem energy_mode_pos {k : Fin 3 → ℤ} (hk : k ∈ frequencies 3 n) (hne : k ≠ 0) :
    0 < energy (mode n k) := by
  have hn := NeZero.pos n
  have hm : mode n k ≠ 0 := by
    intro h
    apply hne
    funext i
    have hi := congrArg (fun p : Momentum 3 => p i) h
    change (k i : ℝ) / (2 * n) = 0 at hi
    rw [div_eq_zero_iff] at hi
    exact_mod_cast hi.resolve_right (by positivity)
  exact lt_of_lt_of_le (by positivity) (energy_lower (mode_mem hn hk))

/-- The Green function inverts the Laplacian on the orthogonal complement of constants. -/
theorem lap_g (y x : Vertex (2 * n)) :
    lap (g y) x = (if x = y then 1 else 0) - 1 / (2 * (n : ℝ)) ^ 3 := by
  have hn := NeZero.pos n
  have hz : (0 : Fin 3 → ℤ) ∈ frequencies 3 n := by
    rw [frequencies, Fintype.mem_piFinset]
    exact fun i => mem_Ico.mpr ⟨by simp, by simpa using hn⟩
  let w (k : Fin 3 → ℤ) (z : Vertex (2 * n)) :=
    Real.cos (2 * π * ⟪mode n k, embed (coord z - coord y)⟫)
  let f := fun (k : Fin 3 → ℤ) (z : Vertex (2 * n)) => w k z * (energy (mode n k))⁻¹
  have hg : g y = fun z => (∑ k ∈ frequencies 3 n, f k z) * ((2 * (n : ℝ))⁻¹)^3 := by
    funext z
    exact mul_comm _ _
  have h : ∀ k ∈ frequencies 3 n, lap (f k) x = w k x - if k = 0 then 1 else 0 := by
    intro k hk
    rw [show lap (f k) x = lap (w k) x * _ from lap_mul_right _ _ _, lap_cos]
    by_cases h0 : k = 0
    · simp [h0, w, mode_zero, energy]
    · rw [ite_eq_right h0, sub_zero, mul_comm (energy _), mul_assoc,
        mul_inv_cancel₀ (energy_mode_pos hk h0).ne', mul_one]
  rw [hg, lap_mul_right, lap_sum _ f, sum_congr rfl h, sum_sub_distrib]
  have hw : ∑ k ∈ frequencies 3 n, w k x =
      if x = y then (2 * (n : ℝ)) ^ 3 else 0 := sum_cos_eq x y
  rw [hw, sum_ite_eq' _ (0 : Fin 3 → ℤ), ite_eq_left hz, sub_mul, one_mul, inv_pow, one_div]
  split
  · rw [mul_inv_cancel₀ (by positivity)]
  · rw [zero_mul]

/-- The Green function has zero spatial average. -/
theorem sum_g (y : Vertex (2 * n)) : ∑ x, g y x = 0 := by
  let w (k : Fin 3 → ℤ) (z : Vertex (2 * n)) :=
    Real.cos (2 * π * ⟪mode n k, embed (coord z - coord y)⟫)
  simp only [g, greenSum, ← mul_sum]
  apply mul_eq_zero_of_right
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [← sum_mul]
  by_cases h0 : k = 0
  · simp [h0, mode_zero, energy]
  have hs := sum_lap (w k)
  simp only [w, lap_cos, ← mul_sum] at hs
  exact mul_eq_zero_of_left ((mul_eq_zero.mp hs).resolve_left (energy_mode_pos hk h0).ne') _

end StatMech.RandomCurrent.Torus
