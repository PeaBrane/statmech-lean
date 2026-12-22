module

public import StatMech.Potts.Cubic.Tilt.Cube
public import StatMech.Potts.Cubic.Walk
public import StatMech.Potts.Cubic.Domination
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic

/-!
# Exponential moments of the first color on the periodic cube

A cube centred at a site bounds the conditional probability of the first color there by its
wired value. Sites in one residue class modulo the side of the cube can be treated one
after another, and convexity of the exponential combines the classes. For a general test
function, write it as a lattice Laplacian plus a spread remainder: Gaussian domination
controls the first part and the residue classes control the second.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

/-- The largest probability of the first color at the centre of a cube of radius `l`. -/
def mark (d q : ℕ) [NeZero q] (β : ℝ) (l : ℕ) : ℝ := 1 / q + (1 - 1 / q) * wiredArm d q β l

namespace Tilt

/-- A convex combination of exponents, each with a bounded exponential moment. -/
theorem expect_exp_convex {Ω ι : Type*} [Fintype Ω] [Fintype ι] (μ : Weight Ω) (w b : ι → ℝ)
    (Y : ι → Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hY : ∀ i, μ.expect (fun ω ↦ Real.exp (Y i ω)) ≤ Real.exp (b i)) :
    μ.expect (fun ω ↦ Real.exp (∑ i, w i * Y i ω)) ≤ Real.exp (∑ i, w i * b i) := by
  have hsum (s : Finset ι) (f : ι → Ω → ℝ) :
      μ.expect (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [sum_insert hi, Weight.expect_add, ih]
  have point (ω : Ω) : Real.exp (∑ i, w i * Y i ω) ≤
      ∑ i, (Real.exp (∑ k, w k * b k) * w i * Real.exp (-b i)) • Real.exp (Y i ω) := by
    have h := convexOn_exp.map_sum_le (t := univ) (w := w) (p := fun i ↦ Y i ω - b i)
      (fun i _ ↦ hw i) h₁ (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, mul_sub, sum_sub_distrib] at h
    calc
      _ = Real.exp (∑ k, w k * b k) * Real.exp (∑ i, w i * Y i ω - ∑ i, w i * b i) := by
        rw [← Real.exp_add, add_sub_cancel]
      _ ≤ Real.exp (∑ k, w k * b k) * ∑ i, w i * Real.exp (Y i ω - b i) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sub_eq_add_neg, Real.exp_add, smul_eq_mul]
        ring
  refine (μ.expect_mono point).trans ?_
  rw [hsum]
  simp only [Weight.expect_smul]
  calc
    _ ≤ ∑ i, (Real.exp (∑ k, w k * b k) * w i * Real.exp (-b i)) * Real.exp (b i) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hY i)
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw i)) (Real.exp_pos _).le)
    _ = _ := by
      simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [← mul_sum, h₁, mul_one]

theorem wiredArm_nonneg (d q : ℕ) [NeZero q] (β : ℝ) (l : ℕ) : 0 ≤ wiredArm d q β l := by
  unfold wiredArm
  rw [← (wiredLaw d q β l).expect_const (0 : ℝ)]
  exact Weight.expect_mono _ fun A ↦ by split <;> simp

theorem mark_nonneg (d q : ℕ) [NeZero q] (β : ℝ) (l : ℕ) : 0 ≤ mark d q β l := by
  have h : (1 : ℝ) / q ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos q))
  exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr h) (wiredArm_nonneg d q β l))

omit [NeZero N] in
/-- Two sites congruent modulo `2 * l` do not lie in each other's open cube. -/
theorem eq_of_near {l : ℕ} (hN : 2 * l ∣ N) {x y : Torus d N} {z : Site d} (hz : z ∈ inner d l)
    (hr : ∀ i, ZMod.castHom hN (ZMod (2 * l)) (x i) = ZMod.castHom hN (ZMod (2 * l)) (y i))
    (h : x + cast N z = y) : x = y := by
  suffices z = 0 by
    rw [← h, this]
    funext i
    simp [cast]
  funext i
  have h₁ := hr i
  rw [← h, Pi.add_apply, map_add, cast, map_intCast, left_eq_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h₁
  have h₂ := mem_inner.mp hz i
  exact Int.eq_zero_of_abs_lt_dvd h₁ (by rw [abs_lt]; push_cast; omega)

/-- Sites with equal residues modulo `2 * l` are removed one at a time. -/
theorem expect_exp_class {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h : 2 * l < N)
    (c : Torus d N → ℝ) (hc : ∀ x, 0 ≤ c x) (S : Finset (Torus d N))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ i,
      ZMod.castHom hN (ZMod (2 * l)) (x i) = ZMod.castHom hN (ZMod (2 * l)) (y i)) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (∑ x ∈ S, c x * first σ x)) ≤
      ∏ x ∈ S, (1 + (Real.exp (c x) - 1) * mark d q β l) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have ih := ih fun a ha b hb ↦ hS a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    simp only [sum_insert hx, prod_insert hx, Real.exp_add]
    have h₀ : 0 ≤ 1 + (Real.exp (c x) - 1) * mark d q β l :=
      add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (hc x)))
        (mark_nonneg d q β l))
    refine (expect_exp_site h x hl (hc x) _ (fun σ ↦ (Real.exp_pos _).le) ?_).trans
      (mul_le_mul_of_nonneg_left ih h₀)
    intro τ σ hσ
    refine congrArg Real.exp (sum_congr rfl fun y hy ↦ ?_)
    have : σ y = τ y := hσ y fun z hz hxy ↦ hx <| by
      rwa [eq_of_near hN hz (hS x (mem_insert_self x S) y (mem_insert_of_mem hy)) hxy]
    simp only [first, this]

theorem factor_le {m t η : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hη : t ≤ η) (hη1 : η ≤ 1) :
    1 + (Real.exp t - 1) * m ≤ Real.exp (m * (1 + η) * t) := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (abs_le.mpr ⟨by linarith, hη.trans hη1⟩))).2
  have h₁ : Real.exp t - 1 ≤ (1 + η) * t := by nlinarith
  calc
    _ ≤ m * (1 + η) * t + 1 := by nlinarith
    _ ≤ _ := Real.add_one_le_exp _

theorem sum_avg (hd : 0 < d) (f : Torus d N → ℝ) : ∑ x, avg f x = ∑ x, f x := by
  unfold avg
  rw [← mul_sum, sum_comm]
  have h (i : Fin d) : ∑ x, (f (x + shift N i) + f (x - shift N i)) = 2 * ∑ x, f x := by
    have h₁ : ∑ x, f (x + shift N i) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) f
    have h₂ : ∑ x, f (x - shift N i) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight _) f
    rw [sum_add_distrib, h₁, h₂, two_mul]
  rw [sum_congr rfl fun i _ ↦ h i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

omit [NeZero N] in
theorem avg_nonneg {f : Torus d N → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Torus d N) : 0 ≤ avg f x :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ add_nonneg (hf _) (hf _))

omit [NeZero N] in
theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Torus d N → ℝ) :
    avg (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ s, avg (f i) x := by
  funext x
  simp only [avg, ← sum_add_distrib, mul_sum]
  exact sum_comm

omit [NeZero N] in
theorem avg_smul (t : ℝ) (f : Torus d N → ℝ) : avg (fun x ↦ t * f x) = fun x ↦ t * avg f x := by
  funext x
  simp only [avg, ← mul_add, ← mul_sum]
  ring

end Tilt

open Tilt

set_option linter.unusedVariables false in
/-- A test function with small values has an exponential moment governed by the wired
probability of the first color in a cube. -/
theorem expect_exp_spread {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hβ : 0 ≤ β)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (c : Torus d N → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hs : ∀ x, (2 * l : ℝ) ^ d * c x ≤ η) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (dot c (first σ))) ≤
      Real.exp (mark d q β l * (1 + η) * ∑ x, c x) := by
  have : NeZero (2 * l) := ⟨by omega⟩
  let ι := Fin d → ZMod (2 * l)
  let R : ℝ := (2 * l : ℝ) ^ d
  have hR : 0 < R := by positivity
  have hcard : (Fintype.card ι : ℝ) = R := by
    simp [ι, R, ZMod.card]
  let red (x : Torus d N) : ι := fun i ↦ ZMod.castHom hN (ZMod (2 * l)) (x i)
  let T (r : ι) : Finset (Torus d N) := univ.filter fun x ↦ red x = r
  have hfib (f : Torus d N → ℝ) : ∑ r, ∑ x ∈ T r, f x = ∑ x, f x :=
    sum_fiberwise univ red f
  have hclass (r : ι) : (torusSpin d N q β).expect
      (fun σ ↦ Real.exp (∑ x ∈ T r, R * c x * first σ x)) ≤
      Real.exp (mark d q β l * (1 + η) * ∑ x ∈ T r, R * c x) := by
    refine (expect_exp_class hl hN (by omega) (fun x ↦ R * c x)
      (fun x ↦ mul_nonneg hR.le (hc x)) (T r) fun x hx y hy i ↦ ?_).trans ?_
    · exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i
    rw [mul_sum, Real.exp_sum]
    refine prod_le_prod₀ (fun x _ ↦ ?_) fun x _ ↦
      factor_le (mark_nonneg d q β l) (mul_nonneg hR.le (hc x)) (hs x) hη1
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hR.le (hc x)))) (mark_nonneg d q β l))
  have h := expect_exp_convex (torusSpin d N q β) (fun _ : ι ↦ R⁻¹) _ _
    (fun _ ↦ inv_nonneg.mpr hR.le)
    (by rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hR.ne']) hclass
  have h₁ (σ : Torus d N → Fin q) :
      ∑ r : ι, R⁻¹ * ∑ x ∈ T r, R * c x * first σ x = dot c (first σ) := by
    simp_rw [mul_assoc, ← mul_sum, inv_mul_cancel_left₀ hR.ne']
    exact hfib fun x ↦ c x * first σ x
  have h₂ : ∑ r : ι, R⁻¹ * (mark d q β l * (1 + η) * ∑ x ∈ T r, R * c x) =
      mark d q β l * (1 + η) * ∑ x, c x := by
    rw [← hfib c, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← mul_sum, mul_left_comm _ R, inv_mul_cancel_left₀ hR.ne']
  simpa only [h₁, h₂] using h

/-- Exponential moment of a nonnegative test function: a truncated Green energy plus the
wired density of the first color. -/
theorem expect_exp_tilt {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N) (h4 : 4 * l ≤ N) (hd : 0 < d)
    (hβ : 0 < β) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (K : ℕ)
    (f : Torus d N → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, (2 * l : ℝ) ^ d * ((1 + δ) / δ * avg^[K + 1] f x) ≤ η) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (dot f (first σ))) ≤
      Real.exp ((1 + δ) * (1 - 1 / q) * green K f / (2 * (2 * d * β)) +
        mark d q β l * (1 + η) * ∑ x, f x) := by
  have hit (j : ℕ) (x : Torus d N) : 0 ≤ avg^[j] f x := by
    induction j generalizing x with
    | zero => exact hf x
    | succ j ih => rw [Function.iterate_succ_apply']; exact avg_nonneg ih x
  have hmass (j : ℕ) : ∑ x, avg^[j] f x = ∑ x, f x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', sum_avg hd, ih]
  let g := avg^[K + 1] f
  let u : Torus d N → ℝ := fun x ↦ ∑ j ∈ range (K + 1), avg^[j] f x
  have hu (x : Torus d N) : u x - avg u x = f x - g x := by
    simp only [u, avg_sum, ← Function.iterate_succ_apply']
    rw [← sum_sub_distrib]
    exact sum_range_sub' (fun j ↦ avg^[j] f x) (K + 1)
  have hu₀ (x : Torus d N) : 0 ≤ u x := sum_nonneg fun j _ ↦ hit j x
  have hgreen : dot u (u - avg u) ≤ green K f := by
    have h₁ : dot u (u - avg u) = green K f - dot u g := by
      simp only [dot, Pi.sub_apply, hu, mul_sub, sum_sub_distrib, green, u, sum_mul]
      rw [sum_comm]
      simp only [mul_comm (f _)]
    rw [h₁]
    exact sub_le_self _ (sum_nonneg fun x _ ↦ mul_nonneg (hu₀ x) (hit _ x))
  have hδ1 : 0 < 1 + δ := by linarith
  have heven : Even N := (even_two_mul l).trans_dvd hN
  -- The Laplacian part, tilted by `1 + δ`.
  have h₁ := expect_exp_drop (q := q) heven (by omega) hd hβ (fun x ↦ (1 + δ) * u x)
  -- The spread part, tilted by `(1 + δ) / δ`.
  have h₂ := expect_exp_spread (q := q) hl hN h4 hβ.le hη hη1 (fun x ↦ (1 + δ) / δ * g x)
    (fun x ↦ mul_nonneg (by positivity) (hit _ x)) hs
  have h := expect_exp_convex (torusSpin d N q β) ![1 / (1 + δ), δ / (1 + δ)]
    ![_, _]
    ![fun σ ↦ dot ((fun x ↦ (1 + δ) * u x) - avg fun x ↦ (1 + δ) * u x) (first σ),
      fun σ ↦ dot (fun x ↦ (1 + δ) / δ * g x) (first σ)]
    (Fin.forall_fin_two.mpr ⟨by simp only [Matrix.cons_val_zero]; positivity,
      by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity⟩)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp)
    (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h₃ (σ : Torus d N → Fin q) :
      1 / (1 + δ) * dot ((fun x ↦ (1 + δ) * u x) - avg fun x ↦ (1 + δ) * u x) (first σ) +
        δ / (1 + δ) * dot (fun x ↦ (1 + δ) / δ * g x) (first σ) = dot f (first σ) := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.sub_apply, avg_smul]
    have := hu x
    rw [← mul_sub, this]
    field_simp
    ring
  simp only [h₃] at h
  refine h.trans (Real.exp_le_exp.mpr (add_le_add ?_ (le_of_eq ?_)))
  · have h₄ : dot (fun x ↦ (1 + δ) * u x) ((fun x ↦ (1 + δ) * u x) - avg fun x ↦ (1 + δ) * u x) =
        (1 + δ) ^ 2 * dot u (u - avg u) := by
      simp only [dot, mul_sum, Pi.sub_apply, avg_smul]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [h₄]
    have hq : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [one_div]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos q)))
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    calc
      _ = (1 + δ) * (1 - 1 / q) * dot u (u - avg u) / (2 * (2 * d * β)) := by
        field_simp
      _ ≤ _ := by gcongr
  · rw [← mul_sum, hmass]
    field_simp

end StatMech.Cubic
