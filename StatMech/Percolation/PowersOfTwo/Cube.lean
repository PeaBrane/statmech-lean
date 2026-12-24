module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Isoperimetry on the cube

For a set `A` of points of the cube `{0,1}^m` let `h(x)` be the number of neighbours of `x` outside
`A`. The sum of `√h(x)` over `A` is at least `√3 |A| (1 - |A| / 2^m)`. So a set that contains a
positive proportion of the cube, but at most half of it, has at least of the order of `2^m / √m`
neighbours.

* `sum_sqrt_boundary`: the inequality for `√h`.
* `vertex_boundary`: the bound for the number of neighbours.
* `edge_boundary`: a bound for the number of edges between a set and its complement.

The inequality is known. With `√2` in place of `√3` it is due to M. Talagrand, *Isoperimetry,
logarithmic Sobolev inequalities on the discrete cube, and Margulis' graph connectivity theorem*,
Geom. Funct. Anal. 3 (1993), 295–314. The constant `√3` follows from a result of S. G. Bobkov and
F. Götze, *Discrete isoperimetric and Poincaré-type inequalities*, Probab. Theory Related Fields 114
(1999), 245–277. The proof is by induction on the dimension, for functions with values in `[0, 1]`,
in the manner of S. G. Bobkov, Ann. Probab. 25 (1997), 206–214.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Excess

namespace Cube

/-- The function `√3 t (1 - t)`. -/
def profile (t : ℝ) : ℝ := √3 * (t * (1 - t))

theorem profile_nonneg {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ profile t :=
  mul_nonneg (Real.sqrt_nonneg 3) (mul_nonneg h₀ (sub_nonneg.mpr h₁))

/-- The two-point inequality, for ordered values. -/
theorem two_point_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * profile ((a + b) / 2) ≤ √(profile b ^ 2 + (b - a) ^ 2) + profile a := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmid : 2 * profile ((a + b) / 2) = profile a + (profile b + √3 * (b - a) ^ 2 / 2) := by
    unfold profile; ring
  have hq : 3 * (b * (1 - b)) + 3 * (b - a) ^ 2 / 4 ≤ 1 := by
    nlinarith [sq_nonneg (1 - 3 * b / 2), mul_nonneg ha (sub_nonneg.mpr hab)]
  have key : (profile b + √3 * (b - a) ^ 2 / 2) ^ 2 ≤ profile b ^ 2 + (b - a) ^ 2 := by
    have h : (profile b + √3 * (b - a) ^ 2 / 2) ^ 2 = profile b ^ 2 +
        √3 ^ 2 * (b * (1 - b) + (b - a) ^ 2 / 4) * (b - a) ^ 2 := by
      unfold profile; ring
    rw [h, h3]
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (b - a))]
  have := Real.le_sqrt_of_sq_le key
  linarith

/-- The two-point inequality. The gradient counts only at the larger value. -/
theorem two_point {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2 * profile ((a + b) / 2) ≤ √(profile a ^ 2 + max (a - b) 0 ^ 2) +
      √(profile b ^ 2 + max (b - a) 0 ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (profile_nonneg ha ha')]
    linarith [two_point_of_le ha h]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (profile_nonneg hb hb'), add_comm a b]
    exact two_point_of_le hb h

/-- The triangle inequality for sums of vectors in the plane. -/
theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    √((∑ x ∈ s, f x) ^ 2 + (∑ x ∈ s, g x) ^ 2) ≤ ∑ x ∈ s, √(f x ^ 2 + g x ^ 2) := by
  have h := norm_sum_le s fun x ↦ (f x + g x * Complex.I : ℂ)
  simp only [Complex.norm_add_mul_I] at h
  rwa [sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Complex.norm_add_mul_I] at h

variable {m : ℕ}

/-- The squared one-sided gradient: only the neighbours with a smaller value count. -/
def drop (f : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ i, max (f x - f (Function.update x i (!x i))) 0 ^ 2

theorem drop_nonneg (f : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : 0 ≤ drop f x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The first digit splits the gradient. -/
theorem drop_cons (f : (Fin (m + 1) → Bool) → ℝ) (b : Bool) (x : Fin m → Bool) :
    drop f (Fin.cons b x) = max (f (Fin.cons b x) - f (Fin.cons (!b) x)) 0 ^ 2 +
      drop (fun y ↦ f (Fin.cons b y)) x := by
  rw [drop, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  rfl

/-- The first digit splits a sum over the cube. -/
theorem sum_cube (g : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x, g x = ∑ x, g (Fin.cons true x) + ∑ x, g (Fin.cons false x) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem sum_mem_Icc {f : (Fin m → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x, f x) / 2 ^ m ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun x _ ↦ (hf x).1) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  refine (sum_le_sum fun x _ ↦ (hf x).2).trans_eq ?_
  simp

/-- One half of the cube in the induction step. -/
theorem half_le (f g : (Fin m → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (ih : 2 ^ m * profile ((∑ x, f x) / 2 ^ m) ≤ ∑ x, √(profile (f x) ^ 2 + drop f x)) :
    2 ^ m * √(profile ((∑ x, f x) / 2 ^ m) ^ 2 +
        max ((∑ x, f x) / 2 ^ m - (∑ x, g x) / 2 ^ m) 0 ^ 2) ≤
      ∑ x, √(profile (f x) ^ 2 + (max (f x - g x) 0 ^ 2 + drop f x)) := by
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have h := sqrt_sum_le univ (fun x ↦ √(profile (f x) ^ 2 + drop f x)) fun x ↦ max (f x - g x) 0
  have hsq (x : Fin m → Bool) : √(profile (f x) ^ 2 + drop f x) ^ 2 + max (f x - g x) 0 ^ 2 =
      profile (f x) ^ 2 + (max (f x - g x) 0 ^ 2 + drop f x) := by
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (drop_nonneg f x))]
    ring
  simp only [hsq] at h
  refine le_trans ?_ h
  have hmem := sum_mem_Icc hf
  have hdiff : 2 ^ m * max ((∑ x, f x) / 2 ^ m - (∑ x, g x) / 2 ^ m) 0 ≤
      ∑ x, max (f x - g x) 0 := by
    rw [mul_max_of_nonneg _ _ hm.le, mul_zero, ← sub_div, mul_div_cancel₀ _ hm.ne',
      ← sum_sub_distrib]
    exact max_le (sum_le_sum fun x _ ↦ le_max_left _ _) (sum_nonneg fun x _ ↦ le_max_right _ _)
  rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _), mul_add, ← mul_pow, ← mul_pow,
    Real.sqrt_sq hm.le]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (mul_nonneg hm.le (profile_nonneg hmem.1 hmem.2)) ih 2
  · exact pow_le_pow_left₀ (mul_nonneg hm.le (le_max_right _ _)) hdiff 2

/-- The functional inequality on the cube, by induction on the dimension. -/
theorem profile_mean_le : ∀ (m : ℕ) (f : (Fin m → Bool) → ℝ), (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    2 ^ m * profile ((∑ x, f x) / 2 ^ m) ≤ ∑ x, √(profile (f x) ^ 2 + drop f x)
  | 0, f, hf => by
    simp only [pow_zero, one_mul, div_one, univ_unique, sum_singleton]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (drop_nonneg f _))
  | m + 1, f, hf => by
    let F (b : Bool) (x : Fin m → Bool) : ℝ := f (Fin.cons b x)
    have hF (b : Bool) (x : Fin m → Bool) : F b x ∈ Set.Icc (0 : ℝ) 1 := hf _
    have h₁ := half_le (F true) (F false) (hF true) (profile_mean_le m _ (hF true))
    have h₀ := half_le (F false) (F true) (hF false) (profile_mean_le m _ (hF false))
    have ht := sum_mem_Icc (hF true)
    have hf' := sum_mem_Icc (hF false)
    have h2 := mul_le_mul_of_nonneg_left (two_point ht.1 ht.2 hf'.1 hf'.2)
      (show (0 : ℝ) ≤ 2 ^ m by positivity)
    rw [sum_cube, sum_cube]
    simp only [drop_cons, Bool.not_true, Bool.not_false]
    have hmean : (∑ x, F true x + ∑ x, F false x) / 2 ^ (m + 1) =
        ((∑ x, F true x) / 2 ^ m + (∑ x, F false x) / 2 ^ m) / 2 := by
      rw [pow_succ]; field_simp
    change 2 ^ (m + 1) * profile ((∑ x, F true x + ∑ x, F false x) / 2 ^ (m + 1)) ≤ _
    rw [hmean, pow_succ]
    refine le_trans (le_of_eq (by ring)) (h2.trans ?_)
    rw [mul_add]
    exact add_le_add h₁ h₀

end Cube

/-- **Isoperimetry on the cube.** For `A ⊆ {0,1}^m` let `h(x)` be the number of neighbours of `x`
outside `A`. Then `∑_{x ∈ A} √h(x) ≥ √3 |A| (1 - |A| / 2^m)`. With `√2` in place of `√3` this is due
to Talagrand. The constant `√3` follows from a result of Bobkov and Götze. -/
theorem sum_sqrt_boundary (m : ℕ) (A : Finset (Fin m → Bool)) :
    √3 * (#A * (1 - #A / 2 ^ m)) ≤
      ∑ x ∈ A, √(#{i | Function.update x i (!x i) ∉ A} : ℝ) := by
  let f : (Fin m → Bool) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have h := Cube.profile_mean_le m f fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hs : ∑ x, f x = #A := by simp [f]
  have hp (x : Fin m → Bool) : Cube.profile (f x) = 0 := by
    by_cases hx : x ∈ A <;> simp [f, hx, Cube.profile]
  have hd (x : Fin m → Bool) : √(Cube.profile (f x) ^ 2 + Cube.drop f x) =
      if x ∈ A then √(#{i | Function.update x i (!x i) ∉ A} : ℝ) else 0 := by
    rw [hp, zero_pow two_ne_zero, zero_add, Cube.drop]
    split_ifs with hx
    · congr 1
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Function.update x i (!x i) ∈ A <;> simp [f, hx, hi]
    · rw [sum_eq_zero fun i _ ↦ ?_, Real.sqrt_zero]
      by_cases hi : Function.update x i (!x i) ∈ A <;> simp [f, hx, hi]
  simp only [hd, hs, sum_ite_mem, univ_inter] at h
  refine le_trans (le_of_eq ?_) h
  unfold Cube.profile
  field_simp

/-- The vertex boundary: at least `√(3 / m) |S| (1 - |S| / 2^m)` points outside `S` have a neighbour
in `S`. -/
theorem vertex_boundary (m : ℕ) (S : Finset (Fin m → Bool)) :
    √3 * (#S * (1 - #S / 2 ^ m)) ≤
      √m * #{x | x ∉ S ∧ ∃ i, Function.update x i (!x i) ∈ S} := by
  have h := sum_sqrt_boundary m Sᶜ
  have hc : (#Sᶜ : ℝ) = 2 ^ m - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
    simp
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [hc] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1
    field_simp
    ring
  have ht (x : Fin m → Bool) : √(#{i | Function.update x i (!x i) ∉ Sᶜ} : ℝ) ≤
      if ∃ i, Function.update x i (!x i) ∈ S then √m else 0 := by
    split_ifs with hx
    · refine Real.sqrt_le_sqrt (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq ?_))
      rw [card_univ, Fintype.card_fin]
    · rw [filter_eq_empty_iff.mpr fun i _ hi ↦ hx ⟨i, by simpa using hi⟩, card_empty,
        Nat.cast_zero, Real.sqrt_zero]
  refine (sum_le_sum fun x _ ↦ ht x).trans_eq ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext x
  simp

/-- At least `(√3 / 2) min(|S|, 2^m - |S|)` edges of the cube join `S` to its complement. -/
theorem edge_boundary (m : ℕ) (S : Finset (Fin m → Bool)) :
    √3 / 2 * min (#S : ℝ) (2 ^ m - #S) ≤
      #{e : (Fin m → Bool) × Fin m | e.1 ∈ S ∧ Function.update e.1 e.2 (!e.1 e.2) ∉ S} := by
  have hT : (0 : ℝ) < 2 ^ m := by positivity
  have hS : (#S : ℝ) ≤ 2 ^ m := by
    have := card_le_univ S
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hS₀ : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have h₁ : min (#S : ℝ) (2 ^ m - #S) / 2 ≤ #S * (1 - #S / 2 ^ m) := by
    rw [one_sub_div hT.ne', ← mul_div_assoc, le_div_iff₀ hT]
    rcases le_total (#S : ℝ) (2 ^ m - #S) with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  have h₂ : ∑ x ∈ S, √(#{i | Function.update x i (!x i) ∉ S} : ℝ) ≤
      #{e : (Fin m → Bool) × Fin m | e.1 ∈ S ∧ Function.update e.1 e.2 (!e.1 e.2) ∉ S} := by
    have hc : #{e : (Fin m → Bool) × Fin m |
        e.1 ∈ S ∧ Function.update e.1 e.2 (!e.1 e.2) ∉ S} =
        ∑ x ∈ S, #{i | Function.update x i (!x i) ∉ S} := by
      rw [card_filter, Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (· ∈ S),
        filter_mem_eq_inter, univ_inter, add_eq_left.mpr]
      · refine sum_congr rfl fun x hx ↦ ?_
        rw [card_filter]
        exact sum_congr rfl fun i _ ↦ by simp [hx]
      · exact sum_eq_zero fun x hx ↦ sum_eq_zero fun i _ ↦ by simp [(mem_filter.mp hx).2]
    rw [hc, Nat.cast_sum]
    refine sum_le_sum fun x _ ↦ Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  refine le_trans ?_ ((sum_sqrt_boundary m S).trans h₂)
  have := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 3)
  linarith

end StatMech.Excess
