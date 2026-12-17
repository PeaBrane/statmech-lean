module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Two-step Jensen inequalities for real partition tilts. A density may vanish, as happens
for inconsistent spin assignments around a cycle. Only the first average must be positive. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Tilt

variable {Ω : Type*} [Fintype Ω]

def step (S : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ := ∑ y, S x y * f y

/-- A symmetric stochastic kernel on a finite space. -/
structure Kernel (S : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1

theorem strictConvexOn_rpow_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ x ^ p := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hav : 0 < a • x + b • y := (convex_Ioi (𝕜 := ℝ) 0) hx hy ha.le hb.le hab
  have hl := mul_lt_mul_of_neg_right (strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab) hp
  rw [add_mul, smul_mul_assoc, smul_mul_assoc] at hl
  simp only [rpow_def_of_pos hav, rpow_def_of_pos (show 0 < x from hx),
    rpow_def_of_pos (show 0 < y from hy)]
  exact (exp_lt_exp.mpr hl).trans_le
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab)

namespace Kernel

variable {S : Ω → Ω → ℝ} {f : Ω → ℝ} {n : ℝ}

theorem adjoint (hS : Kernel S) (f g : Ω → ℝ) :
    ∑ x, f x * step S g x = ∑ x, step S f x * g x := by
  simp only [step, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [hS.symm y x, mul_left_comm, mul_assoc]

theorem sum_step (hS : Kernel S) (f : Ω → ℝ) : ∑ x, step S f x = ∑ x, f x := by
  simpa only [step, mul_one, one_mul, hS.row] using hS.adjoint (fun _ ↦ 1) f

theorem tilt_one (hS : Kernel S) (f : Ω → ℝ) :
    ∑ x, f x * step S (step S f) x ^ ((1 : ℝ) - 1) =
      ∑ x, step S (step S f) x ^ (1 : ℝ) := by
  simp only [sub_self, rpow_zero, mul_one, rpow_one, hS.sum_step]

private theorem middle (hS : Kernel S) (hg : ∀ x, 0 < step S f x) (n : ℝ) :
    ∑ x, f x * step S (fun y ↦ step S f y ^ (n - 1)) x =
      ∑ x, step S (fun y ↦ step S f y ^ n) x := by
  rw [hS.adjoint, hS.sum_step]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [rpow_sub_one (hg x).ne', mul_div_cancel₀ _ (hg x).ne']

private theorem lower_first (hS : Kernel S) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 < step S f x) (hn : n < 1) (x : Ω) :
    f x * step S (step S f) x ^ (n - 1) ≤
      f x * step S (fun y ↦ step S f y ^ (n - 1)) x := by
  apply mul_le_mul_of_nonneg_left _ (hf x)
  exact (strictConvexOn_rpow_neg (sub_neg.mpr hn)).convexOn.map_sum_le
    (fun y _ ↦ hS.nonneg x y) (hS.row x) (p := step S f) (fun y _ ↦ hg y)

private theorem lower_second (hS : Kernel S) (hg : ∀ x, 0 < step S f x)
    (hn : n ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, f x * step S (fun y ↦ step S f y ^ (n - 1)) x ≤
      ∑ x, step S (step S f) x ^ n := by
  rw [hS.middle hg n]
  refine sum_le_sum fun x _ ↦ ?_
  exact (Real.concaveOn_rpow hn.1 hn.2).le_map_sum (fun y _ ↦ hS.nonneg x y)
    (hS.row x) (p := step S f) (fun y _ ↦ (hg y).le)

theorem tilt_le (hS : Kernel S) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < step S f x)
    (hn : n ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, f x * step S (step S f) x ^ (n - 1) ≤ ∑ x, step S (step S f) x ^ n := by
  rcases hn.2.eq_or_lt with h | h
  · exact h.symm ▸ (hS.tilt_one f).le
  exact (sum_le_sum fun x _ ↦ hS.lower_first hf hg h x).trans (hS.lower_second hg hn)

theorem tilt_lt (hS : Kernel S) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < step S f x)
    (hn : n ∈ Set.Ico (0 : ℝ) 1)
    (hvar : ∃ x y z, 0 < f x ∧ 0 < S x y ∧ 0 < S x z ∧ step S f y ≠ step S f z) :
    ∑ x, f x * step S (step S f) x ^ (n - 1) < ∑ x, step S (step S f) x ^ n := by
  refine lt_of_lt_of_le ?_ (hS.lower_second hg ⟨hn.1, hn.2.le⟩)
  refine sum_lt_sum (fun x _ ↦ hS.lower_first hf hg hn.2 x) ?_
  obtain ⟨x, y, z, hx, hy, hz, hne⟩ := hvar
  refine ⟨x, mem_univ _, mul_lt_mul_of_pos_left ?_ hx⟩
  exact ((strictConvexOn_rpow_neg (sub_neg.mpr hn.2)).map_sum_lt_iff_of_nonneg
    (fun y _ ↦ hS.nonneg x y) (hS.row x) (p := step S f) (fun y _ ↦ hg y)).mpr
      ⟨y, mem_univ _, z, mem_univ _, hy.ne', hz.ne', hne⟩

private theorem upper_first (hS : Kernel S) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 < step S f x) (hn : n ∈ Set.Icc (1 : ℝ) 2) :
    ∑ x, step S (fun y ↦ step S f y ^ n) x ≤
      ∑ x, f x * step S (step S f) x ^ (n - 1) := by
  rw [← hS.middle hg n]
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hf x)
  have h : n - 1 ≤ 1 := sub_le_iff_le_add.mpr
    (by simpa only [one_add_one_eq_two] using hn.2)
  exact (Real.concaveOn_rpow (sub_nonneg.mpr hn.1) h).le_map_sum
    (fun y _ ↦ hS.nonneg x y) (hS.row x) (p := step S f) (fun y _ ↦ (hg y).le)

private theorem upper_second (hS : Kernel S) (hg : ∀ x, 0 < step S f x)
    (hn : 1 ≤ n) (x : Ω) :
    step S (step S f) x ^ n ≤ step S (fun y ↦ step S f y ^ n) x := by
  exact (convexOn_rpow hn).map_sum_le (fun y _ ↦ hS.nonneg x y)
    (hS.row x) (p := step S f) (fun y _ ↦ (hg y).le)

theorem le_tilt (hS : Kernel S) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < step S f x)
    (hn : n ∈ Set.Icc (1 : ℝ) 2) :
    ∑ x, step S (step S f) x ^ n ≤ ∑ x, f x * step S (step S f) x ^ (n - 1) := by
  exact (sum_le_sum fun x _ ↦ hS.upper_second hg hn.1 x).trans (hS.upper_first hf hg hn)

theorem lt_tilt (hS : Kernel S) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < step S f x)
    (hn : n ∈ Set.Ioc (1 : ℝ) 2)
    (hvar : ∃ x y z, 0 < f x ∧ 0 < S x y ∧ 0 < S x z ∧ step S f y ≠ step S f z) :
    ∑ x, step S (step S f) x ^ n < ∑ x, f x * step S (step S f) x ^ (n - 1) := by
  refine lt_of_lt_of_le ?_ (hS.upper_first hf hg ⟨hn.1.le, hn.2⟩)
  refine sum_lt_sum (fun x _ ↦ hS.upper_second hg hn.1.le x) ?_
  obtain ⟨x, y, z, _, hy, hz, hne⟩ := hvar
  refine ⟨x, mem_univ _, ?_⟩
  exact ((strictConvexOn_rpow hn.1).map_sum_lt_iff_of_nonneg
    (fun y _ ↦ hS.nonneg x y) (hS.row x) (p := step S f) (fun y _ ↦ (hg y).le)).mpr
      ⟨y, mem_univ _, z, mem_univ _, hy.ne', hz.ne', hne⟩

theorem step_pos (hS : Kernel S) (hf : ∀ x, 0 < f x) (x : Ω) : 0 < step S f x := by
  have hrow : 0 < ∑ y, S x y := (hS.row x).symm ▸ zero_lt_one
  obtain ⟨y, hy, hxy⟩ := (sum_pos_iff_of_nonneg (fun y _ ↦ hS.nonneg x y)).mp hrow
  exact sum_pos' (fun y _ ↦ mul_nonneg (hS.nonneg x y) (hf y).le) ⟨y, hy, mul_pos hxy (hf y)⟩

private theorem step_fixed (hS : Kernel S) (h : ∀ x y, 0 < S x y → f x = f y) :
    step S f = f := by
  funext x
  calc
    step S f x = ∑ y, S x y * f x := by
      refine sum_congr rfl fun y _ ↦ ?_
      rcases (hS.nonneg x y).eq_or_lt with hy | hy
      · simp only [← hy, zero_mul]
      rw [h x y hy]
    _ = f x := by rw [← sum_mul, hS.row, one_mul]

private theorem step_sub_const (hS : Kernel S) (f : Ω → ℝ) (c : ℝ) :
    step S (fun x ↦ f x - c) = fun x ↦ step S f x - c := by
  funext x
  simp only [step, mul_sub, sum_sub_distrib, ← sum_mul, hS.row, one_mul]

/-- A symmetric kernel cannot send a nonconstant first average to a constant.
This lets strictness be tested on the twice-averaged partition function itself. -/
theorem step_varies_iff (hS : Kernel S) (f : Ω → ℝ) :
    (∃ x y, step S f x ≠ step S f y) ↔ ∃ x y, step S (step S f) x ≠ step S (step S f) y := by
  constructor
  · rintro ⟨x, y, hxy⟩
    by_contra! he
    let c := step S (step S f) x
    have hz : ∑ z, (step S f z - c) * (step S f z - c) = 0 := by
      have h := hS.adjoint (fun z ↦ f z - c) (fun z ↦ step S f z - c)
      rw [hS.step_sub_const, hS.step_sub_const] at h
      rw [← h]
      refine sum_eq_zero fun z _ ↦ ?_
      simp only [show step S (step S f) z = c from he z x, sub_self, mul_zero]
    have hc := (sum_mul_self_eq_zero_iff univ (fun z ↦ step S f z - c)).mp hz
    exact hxy ((sub_eq_zero.mp (hc x (mem_univ _))).trans
      (sub_eq_zero.mp (hc y (mem_univ _))).symm)
  · rintro ⟨x, y, hxy⟩
    by_contra! he
    have h := hS.step_fixed (f := step S f) (fun a b _ ↦ he a b)
    rw [h] at hxy
    exact hxy (he x y)

/-- If the first average is constant along every positive transition, both Jensen steps
are equalities at every real exponent. -/
theorem tilt_eq_of_fixed (hS : Kernel S) (hg : ∀ x, 0 < step S f x)
    (h : ∀ x y, 0 < S x y → step S f x = step S f y) (n : ℝ) :
    ∑ x, f x * step S (step S f) x ^ (n - 1) = ∑ x, step S (step S f) x ^ n := by
  have he (p : ℝ) : step S (fun x ↦ step S f x ^ p) = fun x ↦ step S f x ^ p :=
    hS.step_fixed (fun x y hxy ↦ congrArg (fun z : ℝ ↦ z ^ p) (h x y hxy))
  rw [hS.step_fixed h]
  simpa only [he] using hS.middle hg n

private theorem varying_row (hf : ∀ x, 0 < f x)
    (hd : ∀ x, 0 < S x x) (h : ∃ x y, 0 < S x y ∧ step S f x ≠ step S f y) :
    ∃ x y z, 0 < f x ∧ 0 < S x y ∧ 0 < S x z ∧ step S f y ≠ step S f z := by
  obtain ⟨x, y, hxy, hne⟩ := h
  exact ⟨x, x, y, hf x, hd x, hxy, hne⟩

theorem tilt_lt_iff (hS : Kernel S) (hf : ∀ x, 0 < f x) (hd : ∀ x, 0 < S x x)
    (hn : n ∈ Set.Ico (0 : ℝ) 1) :
    ∑ x, f x * step S (step S f) x ^ (n - 1) < ∑ x, step S (step S f) x ^ n ↔
      ∃ x y, 0 < S x y ∧ step S f x ≠ step S f y := by
  refine ⟨fun h ↦ ?_, fun h ↦ hS.tilt_lt (fun x ↦ (hf x).le) (hS.step_pos hf) hn
    (varying_row hf hd h)⟩
  by_contra! he
  exact h.ne (hS.tilt_eq_of_fixed (hS.step_pos hf) he n)

theorem lt_tilt_iff (hS : Kernel S) (hf : ∀ x, 0 < f x) (hd : ∀ x, 0 < S x x)
    (hn : n ∈ Set.Ioc (1 : ℝ) 2) :
    ∑ x, step S (step S f) x ^ n < ∑ x, f x * step S (step S f) x ^ (n - 1) ↔
      ∃ x y, 0 < S x y ∧ step S f x ≠ step S f y := by
  refine ⟨fun h ↦ ?_, fun h ↦ hS.lt_tilt (fun x ↦ (hf x).le) (hS.step_pos hf) hn
    (varying_row hf hd h)⟩
  by_contra! he
  exact h.ne' (hS.tilt_eq_of_fixed (hS.step_pos hf) he n)

/-- With full support it suffices that the density is positive somewhere. -/
theorem step_pos_of_full (hS : Kernel S) (hs : ∀ x y, 0 < S x y) (hf : ∀ x, 0 ≤ f x)
    (hpos : ∃ x, 0 < f x) (x : Ω) : 0 < step S f x := by
  obtain ⟨y, hy⟩ := hpos
  exact sum_pos' (fun z _ ↦ mul_nonneg (hS.nonneg x z) (hf z))
    ⟨y, mem_univ _, mul_pos (hs x y) hy⟩

private theorem varying_of_full (hs : ∀ x y, 0 < S x y) (hpos : ∃ x, 0 < f x)
    (h : ∃ y z, step S f y ≠ step S f z) :
    ∃ x y z, 0 < f x ∧ 0 < S x y ∧ 0 < S x z ∧ step S f y ≠ step S f z := by
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨y, z, hne⟩ := h
  exact ⟨x, y, z, hx, hs x y, hs x z, hne⟩

theorem tilt_lt_iff_of_full (hS : Kernel S) (hs : ∀ x y, 0 < S x y) (hf : ∀ x, 0 ≤ f x)
    (hpos : ∃ x, 0 < f x) (hn : n ∈ Set.Ico (0 : ℝ) 1) :
    ∑ x, f x * step S (step S f) x ^ (n - 1) < ∑ x, step S (step S f) x ^ n ↔
      ∃ x y, step S f x ≠ step S f y := by
  have hg := hS.step_pos_of_full hs hf hpos
  refine ⟨fun h ↦ ?_, fun h ↦ hS.tilt_lt hf hg hn (varying_of_full hs hpos h)⟩
  by_contra! he
  exact h.ne (hS.tilt_eq_of_fixed hg (fun x y _ ↦ he x y) n)

theorem lt_tilt_iff_of_full (hS : Kernel S) (hs : ∀ x y, 0 < S x y) (hf : ∀ x, 0 ≤ f x)
    (hpos : ∃ x, 0 < f x) (hn : n ∈ Set.Ioc (1 : ℝ) 2) :
    ∑ x, step S (step S f) x ^ n < ∑ x, f x * step S (step S f) x ^ (n - 1) ↔
      ∃ x y, step S f x ≠ step S f y := by
  have hg := hS.step_pos_of_full hs hf hpos
  refine ⟨fun h ↦ ?_, fun h ↦ hS.lt_tilt hf hg hn (varying_of_full hs hpos h)⟩
  by_contra! he
  exact h.ne' (hS.tilt_eq_of_fixed hg (fun x y _ ↦ he x y) n)

end Kernel
end StatMech.Tilt
