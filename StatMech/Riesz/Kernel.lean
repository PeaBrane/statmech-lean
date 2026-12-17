module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Continuous
public import StatMech.Riesz.Statement

@[expose] public section

/-!
# The periodic negative-Riesz kernel on `[0, L]`

For `0 < a < 1`, `L > 0` and `0 ≤ r ≤ L`, every paired image term is nonpositive and the partial
sums telescope from below, so the image series converges. This gives the bound `|g(r)| ≤ L^a`, the
reflection symmetry `g(L - r) = g(r)`, and the decomposition `g(r) = -r^a - (L - r)^a + R(r)` with
`R` convex on `[0, L]`.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open Set Filter Topology

/-- The `m`-th paired image term, with image distance `M = (m + 1) L`. -/
def imageTerm (a L r : ℝ) (m : ℕ) : ℝ :=
  |r + (m + 1 : ℝ) * L| ^ a + |r - (m + 1 : ℝ) * L| ^ a - 2 * ((m + 1 : ℝ) * L) ^ a

theorem kernel_eq_tsum (a L r : ℝ) : kernel a L r = -|r| ^ a - ∑' m, imageTerm a L r m := rfl

section Concave

variable {a : ℝ}

/-- Increments of `x ↦ x^a` over intervals of equal length decrease to the right. -/
theorem rpow_add_le_add_rpow (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x y h : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hh : 0 ≤ h) : x ^ a + (y + h) ^ a ≤ (x + h) ^ a + y ^ a := by
  have hc := Real.concaveOn_rpow ha0 ha1
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.2 hxy) hh) with hd | hd
  · obtain rfl : y = x := by linarith [sub_nonneg.2 hxy]
    obtain rfl : h = 0 := by linarith [sub_nonneg.2 hxy]
    simp
  set t := (y - x) / (y - x + h) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hxy) hd.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hd.le
  have hne : y - x + h ≠ 0 := hd.ne'
  have h1 : t * x + (1 - t) * (y + h) = x + h := by
    rw [ht]; field_simp; ring
  have h2 : (1 - t) * x + t * (y + h) = y := by
    rw [ht]; field_simp; ring
  have hx' : x ∈ Ici (0 : ℝ) := hx
  have hyh : y + h ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
  have c1 := hc.2 hx' hyh ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  have c2 := hc.2 hx' hyh (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [h1] at c1
  rw [h2] at c2
  linarith

/-- On a set where an affine function is nonnegative, `-(c r + d)^a` is convex. -/
theorem convexOn_neg_rpow_affine (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {s : Set ℝ} (hs : Convex ℝ s)
    (c d : ℝ) (hpos : ∀ r ∈ s, 0 ≤ c * r + d) : ConvexOn ℝ s fun r ↦ -(c * r + d) ^ a := by
  refine ⟨hs, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have hc := (Real.concaveOn_rpow ha0 ha1).2 (hpos x hx) (hpos y hy) hα hβ hαβ
  simp only [smul_eq_mul] at hc ⊢
  have he : α * (c * x + d) + β * (c * y + d) = c * (α * x + β * y) + d := by
    linear_combination d * hαβ
  rw [he] at hc
  linarith

end Concave

/-- A pointwise-summable series of convex functions is convex. -/
theorem convexOn_tsum {s : Set ℝ} (hs : Convex ℝ s) {f : ℕ → ℝ → ℝ}
    (hf : ∀ m, ConvexOn ℝ s (f m)) (hsum : ∀ x ∈ s, Summable fun m ↦ f m x) :
    ConvexOn ℝ s fun x ↦ ∑' m, f m x := by
  refine ⟨hs, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy := hs hx hy hα hβ hαβ
  calc ∑' m, f m (α • x + β • y) ≤ ∑' m, (α * f m x + β * f m y) :=
        (hsum _ hxy).tsum_le_tsum (fun m ↦ by simpa only [smul_eq_mul] using (hf m).2 hx hy hα hβ hαβ)
          (((hsum x hx).mul_left α).add ((hsum y hy).mul_left β))
    _ = α * ∑' m, f m x + β * ∑' m, f m y := by
        rw [((hsum x hx).mul_left α).tsum_add ((hsum y hy).mul_left β), tsum_mul_left, tsum_mul_left]

section Series

variable {a L r : ℝ}

/-- Closed form of the image term for `0 ≤ r ≤ L`. -/
theorem imageTerm_of_mem (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L) (m : ℕ) :
    imageTerm a L r m =
      (r + (m + 1 : ℝ) * L) ^ a + ((m + 1 : ℝ) * L - r) ^ a - 2 * ((m + 1 : ℝ) * L) ^ a := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM : L ≤ (m + 1 : ℝ) * L := by nlinarith
  rw [imageTerm, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), neg_sub]

/-- The defect `D_m = M^a - (M - r)^a` that telescopes the image terms. -/
private def defect (a L r : ℝ) (m : ℕ) : ℝ := ((m + 1 : ℝ) * L) ^ a - ((m + 1 : ℝ) * L - r) ^ a

private theorem defect_nonneg (ha0 : 0 ≤ a) (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L) (m : ℕ) :
    0 ≤ defect a L r m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM : L ≤ (m + 1 : ℝ) * L := by nlinarith
  rw [defect, sub_nonneg]
  exact Real.rpow_le_rpow (by linarith) (by linarith) ha0

private theorem imageTerm_nonpos (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hrL : r ≤ L) (m : ℕ) : imageTerm a L r m ≤ 0 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM : L ≤ (m + 1 : ℝ) * L := by nlinarith
  rw [imageTerm_of_mem hL hr0 hrL]
  have h := rpow_add_le_add_rpow ha0 ha1 (x := (m + 1 : ℝ) * L - r) (y := (m + 1 : ℝ) * L)
    (h := r) (by linarith) (by linarith) hr0
  rw [sub_add_cancel, add_comm ((m + 1 : ℝ) * L) r] at h
  linarith

private theorem defect_sub_le_imageTerm (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hrL : r ≤ L) (m : ℕ) : defect a L r (m + 1) - defect a L r m ≤ imageTerm a L r m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM : L ≤ (m + 1 : ℝ) * L := by nlinarith
  rw [imageTerm_of_mem hL hr0 hrL, defect, defect]
  have h := rpow_add_le_add_rpow ha0 ha1 (x := (m + 1 : ℝ) * L) (y := (m + 1 : ℝ) * L + L - r)
    (h := r) (by linarith) (by linarith) hr0
  have e1 : (m + 1 : ℝ) * L + L - r + r = ((m + 1 : ℕ) + 1 : ℝ) * L := by push_cast; ring
  have e2 : (m + 1 : ℝ) * L + L - r = ((m + 1 : ℕ) + 1 : ℝ) * L - r := by push_cast; ring
  rw [e1, e2] at h
  rw [add_comm r]
  linarith

private theorem sum_imageTerm_ge (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hrL : r ≤ L) (n : ℕ) : -defect a L r 0 ≤ ∑ m ∈ Finset.range n, imageTerm a L r m := by
  have ht : ∑ m ∈ Finset.range n, (defect a L r (m + 1) - defect a L r m) ≤
      ∑ m ∈ Finset.range n, imageTerm a L r m :=
    Finset.sum_le_sum fun m _ ↦ defect_sub_le_imageTerm ha0 ha1 hL hr0 hrL m
  rw [Finset.sum_range_sub] at ht
  linarith [defect_nonneg ha0 hL hr0 hrL n]

/-- The image series converges on `[0, L]`. -/
theorem summable_imageTerm (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L) :
    Summable (imageTerm a L r) := by
  have hs : Summable fun m ↦ -imageTerm a L r m :=
    summable_of_sum_range_le (c := defect a L r 0)
      (fun m ↦ neg_nonneg.2 (imageTerm_nonpos ha0 ha1 hL hr0 hrL m))
      (fun n ↦ by rw [Finset.sum_neg_distrib]; linarith [sum_imageTerm_ge ha0 ha1 hL hr0 hrL n])
  simpa using hs.neg

theorem tsum_imageTerm_nonpos (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hrL : r ≤ L) : ∑' m, imageTerm a L r m ≤ 0 :=
  tsum_nonpos fun m ↦ imageTerm_nonpos ha0 ha1 hL hr0 hrL m

theorem neg_rpow_le_tsum_imageTerm (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r)
    (hrL : r ≤ L) : -L ^ a ≤ ∑' m, imageTerm a L r m := by
  have hs := summable_imageTerm ha0 ha1 hL hr0 hrL
  have hD : defect a L r 0 ≤ L ^ a := by
    have : (0 : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) * L - r := by simp; linarith
    simp only [defect, Nat.cast_zero, zero_add, one_mul] at this ⊢
    linarith [Real.rpow_nonneg this a]
  have hlim := hs.hasSum.tendsto_sum_nat
  have hge : -defect a L r 0 ≤ ∑' m, imageTerm a L r m :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ sum_imageTerm_ge ha0 ha1 hL hr0 hrL n)
  linarith

/-- `|g(r)| ≤ L^a` on `[0, L]`. -/
theorem abs_kernel_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) (hr0 : 0 ≤ r) (hrL : r ≤ L) :
    |kernel a L r| ≤ L ^ a := by
  have h1 := tsum_imageTerm_nonpos ha0 ha1 hL hr0 hrL
  have hs := summable_imageTerm ha0 ha1 hL hr0 hrL
  have hr : r ^ a ≤ L ^ a := Real.rpow_le_rpow hr0 hrL ha0
  have hra : 0 ≤ r ^ a := Real.rpow_nonneg hr0 a
  have hlo : -defect a L r 0 ≤ ∑' m, imageTerm a L r m :=
    ge_of_tendsto hs.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n ↦ sum_imageTerm_ge ha0 ha1 hL hr0 hrL n)
  have hD : defect a L r 0 ≤ L ^ a := by
    simp only [defect, Nat.cast_zero, zero_add, one_mul]
    linarith [Real.rpow_nonneg (sub_nonneg.2 hrL) a]
  rw [kernel_eq_tsum, abs_of_nonneg hr0, abs_le]
  constructor <;> linarith

end Series

section Reflection

variable {a L : ℝ}

/-- Partial sums of the kernel series. -/
private def partialKernel (a L r : ℝ) (n : ℕ) : ℝ :=
  -|r| ^ a - ∑ m ∈ Finset.range n, imageTerm a L r m

private theorem partialKernel_reflect (hL : 0 < L) {r : ℝ} (hr0 : 0 ≤ r) (hrL : r ≤ L) (n : ℕ) :
    partialKernel a L (L - r) n - partialKernel a L r n =
      ((n : ℝ) * L + r) ^ a - (((n : ℝ) + 1) * L - r) ^ a := by
  induction n with
  | zero =>
    simp [partialKernel, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.2 hrL)]
    ring
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [partialKernel, Finset.sum_range_succ] at ih ⊢
    rw [imageTerm_of_mem hL (sub_nonneg.2 hrL) (by linarith), imageTerm_of_mem hL hr0 hrL]
    have e1 : L - r + ((n : ℝ) + 1) * L = (((n + 1 : ℕ) : ℝ) + 1) * L - r := by push_cast; ring
    have e2 : ((n : ℝ) + 1) * L - (L - r) = (n : ℝ) * L + r := by ring
    have e3 : r + ((n : ℝ) + 1) * L = ((n + 1 : ℕ) : ℝ) * L + r := by push_cast; ring
    have e4 : ((n : ℝ) + 1) * L - r = ((n : ℝ) + 1) * L - r := rfl
    rw [e1, e2, e3]
    linarith

/-- `x^a - y^a ≤ y^(a-1) (x - y)` for `0 < y ≤ x`. -/
private theorem rpow_sub_rpow_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x y : ℝ} (hy : 0 < y)
    (hyx : y ≤ x) : x ^ a - y ^ a ≤ y ^ (a - 1) * (x - y) := by
  set s := (x - y) / y with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hy.le
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ s) ha0 ha1
  have key : x ^ a = y ^ a * (1 + s) ^ a := by
    rw [← Real.mul_rpow hy.le (by linarith)]
    congr 1
    rw [hs]; field_simp; ring
  have hya : 0 ≤ y ^ a := Real.rpow_nonneg hy.le a
  have h1 : y ^ a * (1 + s) ^ a ≤ y ^ a * (1 + s) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hya
  have h2 : y ^ a * s = y ^ (a - 1) * (x - y) := by
    rw [Real.rpow_sub_one hy.ne', hs]; field_simp
  nlinarith

private theorem tendsto_rpow_diff (ha0 : 0 ≤ a) (ha1 : a < 1) (hL : 0 < L) {r : ℝ} (hr0 : 0 ≤ r)
    (hrL : r ≤ L) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * L + r) ^ a - (((n : ℝ) + 1) * L - r) ^ a) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * L) ^ (a - 1) * L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * L) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hL
    have h3 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp h1).mul_const L
    rw [zero_mul] at h3
    refine h3.congr fun n ↦ ?_
    simp only [Function.comp_apply, neg_sub]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnL : 0 < (n : ℝ) * L := by positivity
  have hu : (n : ℝ) * L ≤ (n : ℝ) * L + r := by linarith
  have hv : (n : ℝ) * L ≤ ((n : ℝ) + 1) * L - r := by linarith
  have hB : 0 ≤ ((n : ℝ) * L) ^ (a - 1) := Real.rpow_nonneg hnL.le _
  have hmono : ∀ w, (n : ℝ) * L ≤ w → w ^ (a - 1) ≤ ((n : ℝ) * L) ^ (a - 1) :=
    fun w hw ↦ Real.rpow_le_rpow_of_nonpos hnL hw (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  rcases le_total (((n : ℝ) + 1) * L - r) ((n : ℝ) * L + r) with h | h
  · have hd := rpow_sub_rpow_le ha0 ha1.le (by linarith) h
    have hp := Real.rpow_le_rpow (by linarith) h ha0
    have hm := hmono _ hv
    constructor
    · nlinarith
    · calc ((n : ℝ) * L + r) ^ a - (((n : ℝ) + 1) * L - r) ^ a
          ≤ (((n : ℝ) + 1) * L - r) ^ (a - 1) * (((n : ℝ) * L + r) - (((n : ℝ) + 1) * L - r)) := hd
        _ ≤ ((n : ℝ) * L) ^ (a - 1) * L :=
          mul_le_mul hm (by linarith) (by linarith) hB
  · have hd := rpow_sub_rpow_le ha0 ha1.le (by linarith) h
    have hp := Real.rpow_le_rpow (by linarith) h ha0
    have hm := hmono _ hu
    constructor
    · have : (((n : ℝ) + 1) * L - r) ^ a - ((n : ℝ) * L + r) ^ a ≤ ((n : ℝ) * L) ^ (a - 1) * L :=
        calc (((n : ℝ) + 1) * L - r) ^ a - ((n : ℝ) * L + r) ^ a
            ≤ ((n : ℝ) * L + r) ^ (a - 1) * ((((n : ℝ) + 1) * L - r) - ((n : ℝ) * L + r)) := hd
          _ ≤ ((n : ℝ) * L) ^ (a - 1) * L :=
            mul_le_mul hm (by linarith) (by linarith) hB
      linarith
    · nlinarith

/-- Reflection symmetry `g(L - r) = g(r)` on `[0, L]`. -/
theorem kernel_reflect (ha0 : 0 ≤ a) (ha1 : a < 1) (hL : 0 < L) {r : ℝ} (hr0 : 0 ≤ r)
    (hrL : r ≤ L) : kernel a L (L - r) = kernel a L r := by
  have hlim : ∀ s, 0 ≤ s → s ≤ L →
      Tendsto (partialKernel a L s) atTop (𝓝 (kernel a L s)) := fun s hs0 hsL ↦
    ((summable_imageTerm ha0 ha1.le hL hs0 hsL).hasSum.tendsto_sum_nat).const_sub _
  have h1 := hlim (L - r) (sub_nonneg.2 hrL) (by linarith)
  have h2 := (hlim r hr0 hrL).add (tendsto_rpow_diff ha0 ha1 hL hr0 hrL)
  rw [add_zero] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  rw [← partialKernel_reflect hL hr0 hrL n]
  ring

end Reflection

section Convexity

variable {a L : ℝ}

/-- The regular part `R(r) = g(r) + r^a + (L - r)^a` of the kernel on `[0, L]`. -/
def kernelRest (a L r : ℝ) : ℝ := kernel a L r + r ^ a + (L - r) ^ a

/-- The regular part is convex on `[0, L]`. -/
theorem convexOn_kernelRest (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) :
    ConvexOn ℝ (Icc 0 L) (kernelRest a L) := by
  have hI : Convex ℝ (Icc (0 : ℝ) L) := convex_Icc 0 L
  -- The tail terms `-T_{m+1}` are convex on `[0, L]`.
  have htail : ∀ m : ℕ, ConvexOn ℝ (Icc 0 L) fun r ↦ -imageTerm a L r (m + 1) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hM : L ≤ (((m + 1 : ℕ) : ℝ) + 1) * L := by push_cast; nlinarith
    have h1 := convexOn_neg_rpow_affine ha0 ha1 hI 1 ((((m + 1 : ℕ) : ℝ) + 1) * L)
      (fun r hr ↦ by linarith [hr.1])
    have h2 := convexOn_neg_rpow_affine ha0 ha1 hI (-1) ((((m + 1 : ℕ) : ℝ) + 1) * L)
      (fun r hr ↦ by linarith [hr.2])
    refine ((h1.add h2).add_const (2 * ((((m + 1 : ℕ) : ℝ) + 1) * L) ^ a)).congr fun r hr ↦ ?_
    simp only [Pi.add_apply]
    rw [imageTerm_of_mem hL hr.1 hr.2]
    ring_nf
  have hsum : ∀ r ∈ Icc 0 L, Summable fun m ↦ -imageTerm a L r (m + 1) := fun r hr ↦
    ((summable_nat_add_iff 1).2 (summable_imageTerm ha0 ha1 hL hr.1 hr.2)).neg
  have hT := convexOn_tsum hI htail hsum
  have h0 := convexOn_neg_rpow_affine ha0 ha1 hI 1 L (fun r hr ↦ by linarith [hr.1])
  refine ((hT.add h0).add_const (2 * L ^ a)).congr fun r hr ↦ ?_
  have hs := summable_imageTerm ha0 ha1 hL hr.1 hr.2
  simp only [Pi.add_apply, kernelRest, kernel_eq_tsum, abs_of_nonneg hr.1, tsum_neg]
  rw [hs.tsum_eq_zero_add, imageTerm_of_mem hL hr.1 hr.2 0]
  push_cast
  ring_nf

/-- The kernel is convex on `[0, L]`. -/
theorem convexOn_kernel (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) :
    ConvexOn ℝ (Icc 0 L) (kernel a L) := by
  have h1 := convexOn_neg_rpow_affine ha0 ha1 (convex_Icc (0 : ℝ) L) 1 0
    (fun r hr ↦ by simpa using hr.1)
  have h2 := convexOn_neg_rpow_affine ha0 ha1 (convex_Icc (0 : ℝ) L) (-1) L
    (fun r hr ↦ by linarith [hr.2])
  refine ((convexOn_kernelRest ha0 ha1 hL).add (h1.add h2)).congr fun r _ ↦ ?_
  simp only [kernelRest, Pi.add_apply]
  ring_nf

theorem continuousOn_kernel (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 0 < L) :
    ContinuousOn (kernel a L) (Ioo 0 L) := by
  simpa only [interior_Icc] using (convexOn_kernel ha0 ha1 hL).continuousOn_interior

end Convexity

end

end Peapods.NegativeRiesz
