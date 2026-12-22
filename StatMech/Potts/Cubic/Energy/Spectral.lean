module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Moments of a symmetric averaging matrix

For a symmetric matrix with nonnegative entries and unit row sums, the quadratic forms
`f ⬝ᵥ P ^ j *ᵥ f` are the moments of a finite positive measure on `[-1, 1]`. Two consequences are
used for the walk energy: a power-mean inequality, and a bound on the sum of the first 25 moments
by the zeroth and the twenty-fourth.
-/
@[expose] public section
noncomputable section
open Finset Matrix
namespace StatMech.Cubic.Energy

variable {ι : Type*} [Fintype ι]

theorem abs_eigenvalue_le_one {P : Matrix ι ι ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (h1 : ∀ x, ∑ y, P x y = 1) {v : ι → ℝ} (hv : v ≠ 0) {w : ℝ} (h : P *ᵥ v = w • v) :
    |w| ≤ 1 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
  have : Nonempty ι := ⟨z⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x ↦ |v x|
  have hpos : 0 < |v x| := (abs_pos.mpr hz).trans_le (hx z)
  refine le_of_mul_le_mul_right ?_ hpos
  calc |w| * |v x| = |∑ y, P x y * v y| := by
        rw [← abs_mul]
        exact congrArg abs (congrFun h x).symm
    _ ≤ ∑ y, P x y * |v x| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hP x y)]
        exact mul_le_mul_of_nonneg_left (hx y) (hP x y)
    _ = 1 * |v x| := by rw [← sum_mul, h1]

/-- The quadratic forms of the powers of `P` are moments of a positive measure on `[-1, 1]`. -/
theorem exists_moments [DecidableEq ι] {P : Matrix ι ι ℝ} (hs : P.IsHermitian)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (f : ι → ℝ) :
    ∃ w c : ι → ℝ, (∀ i, |w i| ≤ 1) ∧ (∀ i, 0 ≤ c i) ∧
      ∀ j : ℕ, f ⬝ᵥ (P ^ j *ᵥ f) = ∑ i, c i * w i ^ j := by
  set b := hs.eigenvectorBasis
  set w := hs.eigenvalues
  have hb (i : ι) : P *ᵥ (b i).ofLp = w i • (b i).ofLp := hs.mulVec_eigenvectorBasis i
  have hpow (i : ι) (j : ℕ) : P ^ j *ᵥ (b i).ofLp = w i ^ j • (b i).ofLp := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mulVec_mulVec, hb, mulVec_smul, ih, smul_smul, pow_succ']
  let c (i : ι) : ℝ := f ⬝ᵥ (b i).ofLp
  have hf : f = ∑ i, c i • (b i).ofLp := by
    have h := b.sum_repr (WithLp.toLp 2 f)
    have h' := congrArg WithLp.ofLp h
    rw [WithLp.ofLp_sum] at h'
    refine h'.symm.trans (sum_congr rfl fun i _ ↦ ?_)
    rw [WithLp.ofLp_smul, b.repr_apply_apply]
    congr 1
  refine ⟨w, fun i ↦ c i ^ 2, fun i ↦ ?_, fun i ↦ sq_nonneg _, fun j ↦ ?_⟩
  · refine abs_eigenvalue_le_one hP h1 (fun h ↦ ?_) (hb i)
    have h0 : b i = 0 := by
      ext x
      exact congrFun h x
    have := b.orthonormal.1 i
    simp [h0] at this
  · have h : P ^ j *ᵥ f = ∑ i, (c i * w i ^ j) • (b i).ofLp := by
      conv_lhs => rw [hf]
      rw [← mulVecLin_apply, map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mulVecLin_apply, mulVec_smul, hpow, smul_smul]
    rw [h, dotProduct_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    change c i * w i ^ j * c i = _
    ring

/-- A power-mean inequality for the even moments. -/
theorem moment_pow_le [DecidableEq ι] {P : Matrix ι ι ℝ} (hs : P.IsHermitian)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (f : ι → ℝ) (hf : 0 < f ⬝ᵥ f) (m : ℕ) :
    (f ⬝ᵥ (P ^ 2 *ᵥ f) / (f ⬝ᵥ f)) ^ m ≤ f ⬝ᵥ (P ^ (2 * m) *ᵥ f) / (f ⬝ᵥ f) := by
  obtain ⟨w, c, -, hc, h⟩ := exists_moments hs hP h1 f
  have h0 : f ⬝ᵥ f = ∑ i, c i := by simpa using h 0
  have hm := Real.pow_arith_mean_le_arith_mean_pow univ (fun i ↦ c i / (f ⬝ᵥ f))
    (fun i ↦ w i ^ 2) (fun i _ ↦ div_nonneg (hc i) hf.le)
    (by rw [← sum_div, ← h0, div_self hf.ne']) (fun i _ ↦ sq_nonneg _) m
  rw [h, h, sum_div, sum_div]
  convert hm using 3 with i _ i _
  · ring
  · rw [pow_mul]
    ring

private theorem line_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    2.55 * 10 ^ 9 * (t ^ 24 * (1 + 24 * (s / t - 1))) ≤ 2.55 * 10 ^ 9 * s ^ 24 := by
  have h := one_add_mul_le_pow (a := s / t - 1) (by linarith [div_nonneg hs ht.le]) 24
  have h' : s ^ 24 = t ^ 24 * (1 + (s / t - 1)) ^ 24 := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  rw [h']
  push_cast at h
  gcongr

/-- The scalar inequality behind the energy bound. The gap is about `1.4e-4` near `s = 0.3527`,
so the high power is replaced by its tangents at three points around it. -/
theorem geom_le {s : ℝ} (hs : |s| ≤ 1) :
    ∑ j ∈ range 25, s ^ j ≤ 1.51 + 2.55 * 10 ^ 9 * s ^ 24 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  have h24 : 0 ≤ s ^ 24 := by positivity
  have hsum : (1 - s) * ∑ j ∈ range 25, s ^ j = 1 - s ^ 25 := by
    have := geom_sum_mul s 25
    linarith
  have key {B : ℝ} (h1 : s < 1) (h0 : 0 ≤ s) (hB : 1 ≤ B * (1 - s)) :
      ∑ j ∈ range 25, s ^ j ≤ B := by
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr h1)
    have : 0 ≤ s ^ 25 := by positivity
    linarith
  rcases lt_or_ge s 0 with h0 | h0
  · have hneg : -s ^ 25 ≤ -s := by
      have h' : s ^ 25 = s ^ 24 * s := by ring
      have : s ^ 24 ≤ 1 := by
        rw [← abs_of_nonneg h24, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hs
      nlinarith
    have : ∑ j ∈ range 25, s ^ j ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 1 - s by linarith)
      linarith
    linarith
  rcases le_or_gt 0.55 s with h5 | h5
  · have hle : ∑ j ∈ range 25, s ^ j ≤ 25 := by
      calc ∑ j ∈ range 25, s ^ j ≤ ∑ j ∈ range 25, (1 : ℝ) :=
            sum_le_sum fun j _ ↦ pow_le_one₀ h0 hr
        _ = 25 := by simp
    have : (0.55 : ℝ) ^ 24 ≤ s ^ 24 := by gcongr
    norm_num at this ⊢
    linarith
  have h1 : s < 1 := by linarith
  rcases le_or_gt s 0.3377 with ha | ha
  · refine key h1 h0 ?_
    nlinarith
  have line (t : ℝ) (ht : 0 < t) := line_le h0 ht
  rcases le_or_gt s 0.3467 with hb | hb
  · refine (key (B := 1.51 + _) h1 h0 ?_).trans (add_le_add_right (line 0.34 (by norm_num)) _)
    norm_num
    nlinarith
  rcases le_or_gt s 0.358 with hc | hc
  · refine (key (B := 1.51 + _) h1 h0 ?_).trans (add_le_add_right (line 0.3527 (by norm_num)) _)
    norm_num
    nlinarith
  · refine (key (B := 1.51 + _) h1 h0 ?_).trans (add_le_add_right (line 0.3587 (by norm_num)) _)
    norm_num
    nlinarith

/-- The first 25 moments are bounded by the zeroth and the twenty-fourth. -/
theorem moments_le [DecidableEq ι] {P : Matrix ι ι ℝ} (hs : P.IsHermitian)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (f : ι → ℝ) :
    ∑ j ∈ range 25, f ⬝ᵥ (P ^ j *ᵥ f) ≤
      1.51 * (f ⬝ᵥ f) + 2.55 * 10 ^ 9 * (f ⬝ᵥ (P ^ 24 *ᵥ f)) := by
  obtain ⟨w, c, hw, hc, h⟩ := exists_moments hs hP h1 f
  have h0 : f ⬝ᵥ f = ∑ i, c i := by simpa using h 0
  simp only [h, h0]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sum]
  calc _ ≤ c i * (1.51 + 2.55 * 10 ^ 9 * w i ^ 24) :=
        mul_le_mul_of_nonneg_left (geom_le (hw i)) (hc i)
    _ = _ := by ring

end StatMech.Cubic.Energy
