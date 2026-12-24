module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Angles between lattice vectors

The angle between two vectors of the square lattice, its sum along a sequence of vectors, and the
number of times that such a sequence crosses the ray to the east.

* `ang_add`: angles below a right angle are additive.
* `ang_eq_heading`: the angle is the difference of the directions, up to a full turn if the ray to
  the east is crossed.
-/
@[expose] public section
noncomputable section
open Real
namespace StatMech.Tiles

def dot (z w : ℤ × ℤ) : ℤ := z.1 * w.1 + z.2 * w.2

/-- The angle from `z` to `w`, in `(-π, π]`. -/
def ang (z w : ℤ × ℤ) : ℝ := Complex.arg ⟨(dot z w : ℝ), ((z.1 * w.2 - z.2 * w.1 : ℤ) : ℝ)⟩

/-- The direction of `z`, with the cut along the ray to the east: `0` is west. -/
def heading (z : ℤ × ℤ) : ℝ := Complex.arg ⟨((-z.1 : ℤ) : ℝ), ((-z.2 : ℤ) : ℝ)⟩

private theorem dot_self_pos {z w : ℤ × ℤ} (h : 0 < dot z w) :
    0 < dot z z ∧ 0 < dot w w := by
  unfold dot at *
  constructor
  · by_contra hc
    have h₁ : z.1 = 0 := by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    have h₂ : z.2 = 0 := by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    simp [h₁, h₂] at h
  · by_contra hc
    have h₁ : w.1 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
    have h₂ : w.2 = 0 := by nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
    simp [h₁, h₂] at h

theorem abs_ang_lt {z w : ℤ × ℤ} (h : 0 < dot z w) : |ang z w| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by simpa using h))

private theorem ne_zero_of_dot {z w : ℤ × ℤ} (h : 0 < dot z w) :
    (⟨(dot z w : ℝ), ((z.1 * w.2 - z.2 * w.1 : ℤ) : ℝ)⟩ : ℂ) ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp at this
  omega

theorem ang_add {z w v : ℤ × ℤ} (h₁ : 0 < dot z w) (h₂ : 0 < dot w v) :
    ang z w + ang w v = ang z v := by
  have b₁ := abs_lt.1 (abs_ang_lt h₁)
  have b₂ := abs_lt.1 (abs_ang_lt h₂)
  have hw : (0 : ℝ) < (dot w w : ℤ) := by exact_mod_cast (dot_self_pos h₁).2
  have key := (Complex.arg_mul_eq_add_arg_iff (ne_zero_of_dot h₁) (ne_zero_of_dot h₂)).2
    ⟨by unfold ang at *; linarith [b₁.1, b₂.1], by unfold ang at *; linarith [b₁.2, b₂.2]⟩
  refine (key.symm.trans ?_).trans (Complex.arg_real_mul _ hw)
  congr 1
  apply Complex.ext <;> simp [dot] <;> ring

theorem ang_neg (z w : ℤ × ℤ) : ang (-z) (-w) = ang z w := by
  simp [ang, dot]

theorem ang_self (z : ℤ × ℤ) : ang z z = 0 := by
  unfold ang
  rw [Complex.arg_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ dot z z := by unfold dot; nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    simpa using this
  · simp only [Int.cast_eq_zero]; ring

theorem ang_left {z : ℤ × ℤ} (h : z ≠ 0) : ang z (-z.2, z.1) = π / 2 := by
  unfold ang
  rw [Complex.arg_eq_pi_div_two_iff]
  refine ⟨by simp only [dot, Int.cast_eq_zero]; ring, ?_⟩
  have : 0 < z.1 * z.1 - z.2 * -z.2 := by
    rcases ne_or_eq z.1 0 with h₁ | h₁
    · nlinarith [mul_self_pos.2 h₁, mul_self_nonneg z.2]
    · have h₂ : z.2 ≠ 0 := fun h₂ ↦ h (Prod.ext h₁ h₂)
      nlinarith [mul_self_pos.2 h₂, mul_self_nonneg z.1]
  exact Int.cast_pos.2 this

theorem ang_right {z : ℤ × ℤ} (h : z ≠ 0) : ang z (z.2, -z.1) = -(π / 2) := by
  unfold ang
  rw [Complex.arg_eq_neg_pi_div_two_iff]
  refine ⟨by simp only [dot, Int.cast_eq_zero]; ring, ?_⟩
  have : z.1 * -z.1 - z.2 * z.2 < 0 := by
    rcases ne_or_eq z.1 0 with h₁ | h₁
    · nlinarith [mul_self_pos.2 h₁, mul_self_nonneg z.2]
    · have h₂ : z.2 ≠ 0 := fun h₂ ↦ h (Prod.ext h₁ h₂)
      nlinarith [mul_self_pos.2 h₂, mul_self_nonneg z.1]
  exact Int.cast_lt_zero.2 this

private theorem arg_pos {z : ℂ} (h : 0 < z.im) : 0 < z.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le)
    fun e ↦ h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2

theorem heading_east {z : ℤ × ℤ} (h₁ : 0 < z.1) (h₂ : z.2 = 0) : heading z = π := by
  unfold heading
  rw [Complex.arg_eq_pi_iff]
  exact ⟨by simpa using h₁, by simp [h₂]⟩

theorem heading_west {z : ℤ × ℤ} (h₁ : z.1 < 0) (h₂ : z.2 = 0) : heading z = 0 := by
  unfold heading
  rw [Complex.arg_eq_zero_iff]
  exact ⟨by simpa using h₁.le, by simp [h₂]⟩

/-- **The angle and the directions.** The last two terms count the crossings of the ray to the
east: a sequence of vectors leaves the ray upwards, or reaches it from above. -/
theorem ang_eq_heading {z w : ℤ × ℤ} (h : 0 < dot z w) (h' : |w.2 - z.2| ≤ 1) :
    ang z w = heading w - heading z + 2 * π * ((if z.2 = 0 ∧ 0 < z.1 ∧ 0 < w.2 then 1 else 0) -
      if w.2 = 0 ∧ 0 < w.1 ∧ 0 < z.2 then 1 else 0) := by
  have hπ := pi_pos
  obtain ⟨b₁, b₂⟩ := abs_lt.1 (abs_ang_lt h)
  obtain ⟨hz, -⟩ := dot_self_pos h
  have hz' : (0 : ℝ) < (dot z z : ℤ) := by exact_mod_cast hz
  set x : ℂ := ⟨((-z.1 : ℤ) : ℝ), ((-z.2 : ℤ) : ℝ)⟩ with hx
  set y : ℂ := ⟨(dot z w : ℝ), ((z.1 * w.2 - z.2 * w.1 : ℤ) : ℝ)⟩ with hy
  have hx0 : x ≠ 0 := by
    intro e
    have e₁ : z.1 = 0 := by simpa [hx] using congrArg Complex.re e
    have e₂ : z.2 = 0 := by simpa [hx] using congrArg Complex.im e
    simp [dot, e₁, e₂] at hz
  have hmul : (x * y).arg = heading w := by
    refine Eq.trans ?_ (Complex.arg_real_mul _ hz')
    congr 1
    apply Complex.ext <;> simp [hx, hy, dot] <;> ring
  have ez : heading z = x.arg := rfl
  have ey : ang z w = y.arg := rfl
  obtain ⟨-, m₂⟩ := Complex.arg_mem_Ioc x
  have m₁ := Complex.neg_pi_lt_arg x
  have lx : x.arg ≤ π / 2 ∨ (0 < z.1 ∧ z.2 ≤ 0) := by
    by_cases c : x.arg ≤ π / 2
    · exact .inl c
    · rw [Complex.arg_le_pi_div_two_iff, not_or] at c
      right; simpa [hx] using c
  have lx' : -(π / 2) ≤ x.arg ∨ (0 < z.1 ∧ 0 < z.2) := by
    by_cases c : -(π / 2) ≤ x.arg
    · exact .inl c
    · rw [Complex.neg_pi_div_two_le_arg_iff, not_or] at c
      right; simpa [hx] using c
  have lw : heading w ≤ π / 2 ∨ (0 < w.1 ∧ w.2 ≤ 0) := by
    by_cases c : heading w ≤ π / 2
    · exact .inl c
    · unfold heading at c
      rw [Complex.arg_le_pi_div_two_iff, not_or] at c
      right; simpa using c
  have lw' : -(π / 2) ≤ heading w ∨ (0 < w.1 ∧ 0 < w.2) := by
    by_cases c : -(π / 2) ≤ heading w
    · exact .inl c
    · unfold heading at c
      rw [Complex.neg_pi_div_two_le_arg_iff, not_or] at c
      right; simpa using c
  rw [abs_le] at h'
  rw [ez, ey]
  rw [ey] at b₁ b₂
  rcases lt_or_ge π (x.arg + y.arg) with c | c
  · have e := Complex.arg_mul_eq_add_arg_sub_two_pi_iff.2 c
    rw [hmul] at e
    have p₁ := lx.resolve_left (by linarith)
    have p₂ := lw'.resolve_left (by linarith)
    rw [ite_eq_left ⟨by omega, p₁.1, p₂.2⟩, ite_eq_right (by omega), e]
    ring
  rcases le_or_gt (x.arg + y.arg) (-π) with c' | c'
  · have e := Complex.arg_mul_eq_add_arg_add_two_pi_iff.2 c'
    rw [hmul] at e
    have p₁ := lx'.resolve_left (by linarith)
    have p₂ := lw.resolve_left (by linarith)
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, p₂.1, p₁.2⟩, e]
    ring
  have e := (Complex.arg_mul_eq_add_arg_iff hx0 (ne_zero_of_dot h)).2 ⟨c', c⟩
  rw [hmul] at e
  rw [ite_eq_right, ite_eq_right, e]
  · ring
  · rintro ⟨q₁, q₂, q₃⟩
    rw [heading_east q₂ q₁] at e
    have : y.arg < 0 := by
      rw [Complex.arg_neg_iff]
      have : z.1 * w.2 - z.2 * w.1 < 0 := by rw [q₁]; nlinarith
      exact Int.cast_lt_zero.2 this
    linarith
  · rintro ⟨q₁, q₂, q₃⟩
    have : 0 < y.arg := by
      apply arg_pos
      have : 0 < z.1 * w.2 - z.2 * w.1 := by rw [q₁]; nlinarith
      exact Int.cast_pos.2 this
    rw [← ez, heading_east q₂ q₁] at c
    linarith

private theorem arg_one_one : Complex.arg ⟨1, 1⟩ = π / 4 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  have := Complex.arg_mul_cos_add_sin_mul_I h2 (θ := π / 4)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_four, sin_pi_div_four] at this
  rw [← this]
  congr 1
  apply Complex.ext <;> simp [-Complex.ofReal_div, hs]

/-- The directions of the four diagonal steps. -/
theorem heading_diag : heading (-1, -1) = π / 4 ∧ heading (1, 1) = -(3 * π / 4) ∧
    heading (-1, 1) = -(π / 4) ∧ heading (1, -1) = 3 * π / 4 := by
  have hπ := pi_pos
  have e₁ := arg_one_one
  have e₂ : Complex.arg ⟨-1, -1⟩ = -(3 * π / 4) := by
    have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := ⟨1, 1⟩) (by norm_num)
    rw [e₁] at h
    rw [show (⟨-1, -1⟩ : ℂ) = -⟨1, 1⟩ by apply Complex.ext <;> simp, h]
    ring
  have e₃ : Complex.arg ⟨1, -1⟩ = -(π / 4) := by
    have h := Complex.arg_conj ⟨1, 1⟩
    rw [e₁, ite_eq_right (by linarith)] at h
    rw [← h]
    congr 1
  have e₄ : Complex.arg ⟨-1, 1⟩ = 3 * π / 4 := by
    have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := ⟨1, -1⟩) (by norm_num)
    rw [e₃] at h
    rw [show (⟨-1, 1⟩ : ℂ) = -⟨1, -1⟩ by apply Complex.ext <;> simp, h]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold heading
  · rw [← e₁]; congr 1; apply Complex.ext <;> simp
  · rw [← e₂]; congr 1; apply Complex.ext <;> simp
  · rw [← e₃]; congr 1; apply Complex.ext <;> simp
  · rw [← e₄]; congr 1; apply Complex.ext <;> simp

end StatMech.Tiles
