module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants of real Gram matrices

Upper bounds for the determinant of a positive definite matrix by its trace, the determinant of a
Gram matrix of two stacked families of vectors, and the inequalities that follow from them: the
determinant is submodular, and restricting vectors to some of their coordinates changes it by an
amount that the orthogonal projection onto their span controls.
-/

@[expose] public section
noncomputable section
open Matrix Real
namespace StatMech.CutCount.LatticeDet

variable {α β γ F n : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype F] [Fintype n]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq F] [DecidableEq n]

/-- The logarithm of a determinant is bounded by the trace, with a free scale `l`. -/
theorem log_det_le {X : Matrix n n ℝ} (hX : X.PosDef) {l : ℝ} (hl : 0 < l) :
    log X.det ≤ Fintype.card n * log l + X.trace / l - Fintype.card n := by
  have h := hX.isHermitian.det_eq_prod_eigenvalues
  have ht := hX.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h ht
  rw [h, ht, log_prod fun i _ ↦ (hX.eigenvalues_pos i).ne']
  have hi (i : n) : log (hX.isHermitian.eigenvalues i) ≤
      log l + hX.isHermitian.eigenvalues i / l - 1 := by
    have h1 := log_le_sub_one_of_pos (div_pos (hX.eigenvalues_pos i) hl)
    rw [log_div (hX.eigenvalues_pos i).ne' hl.ne'] at h1
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  simp

open scoped MatrixOrder in
theorem exists_factor {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ R : Matrix n n ℝ, R.det ≠ 0 ∧ S = Rᵀ * R := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hR
  refine ⟨R, fun h ↦ hS.det_pos.ne' ?_, hR⟩
  rw [hR, det_mul, h, mul_zero]

/-- The bound by the trace, relative to a second positive definite matrix `G`. -/
theorem log_det_le_relative {G A : Matrix n n ℝ} (hG : G.PosDef) (hA : A.PosDef) {l : ℝ}
    (hl : 0 < l) :
    log A.det ≤ log G.det + Fintype.card n * log l + (G⁻¹ * A).trace / l - Fintype.card n := by
  obtain ⟨R, hR, hS⟩ := exists_factor hG.inv
  have hX : (R * A * Rᵀ).PosDef := by
    have h := hA.posSemidef.mul_mul_conjTranspose_same R
    rw [conjTranspose_eq_transpose_of_trivial] at h
    refine h.posDef_iff_det_ne_zero.mpr ?_
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hR hA.det_pos.ne') hR
  have h := log_det_le hX hl
  have ht : (R * A * Rᵀ).trace = (G⁻¹ * A).trace := by rw [trace_mul_cycle, hS]
  have hd : (R * A * Rᵀ).det = A.det / G.det := by
    have h1 := congrArg det hS
    rw [det_nonsing_inv, det_mul, det_transpose, Ring.inverse_eq_inv'] at h1
    rw [det_mul, det_mul, det_transpose, div_eq_mul_inv, h1]
    ring
  rw [hd, ht, log_div hA.det_pos.ne' hG.det_pos.ne'] at h
  linarith

theorem trace_mul_nonneg {S P : Matrix n n ℝ} (hS : S.PosDef) (hP : P.PosSemidef) :
    0 ≤ (S * P).trace := by
  obtain ⟨R, -, rfl⟩ := exists_factor hS
  have h := (hP.mul_mul_conjTranspose_same R).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle] at h

/-- The determinant is monotone on positive definite matrices. -/
theorem det_mono {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (B - A).PosSemidef) : A.det ≤ B.det := by
  have h1 := log_det_le_relative hB hA one_pos
  have h2 := trace_mul_nonneg hB.inv h
  rw [mul_sub, trace_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
    trace_one] at h2
  rw [log_one, mul_zero, div_one] at h1
  exact (log_le_log_iff hA.det_pos hB.det_pos).mp (by linarith)

omit [Fintype α] [DecidableEq α] [DecidableEq F] in
theorem gram_posSemidef (A : Matrix α F ℝ) : (A * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

omit [DecidableEq F] in
omit [DecidableEq F] in
theorem gram_posDef {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) : (A * Aᵀ).PosDef :=
  (gram_posSemidef A).posDef_iff_det_ne_zero.mpr h

/-- The orthogonal projection onto the span of the rows of `A`. -/
def proj (A : Matrix α F ℝ) : Matrix F F ℝ := Aᵀ * (A * Aᵀ)⁻¹ * A

/-- The orthogonal projection off the span of the rows of `A`. -/
def res (A : Matrix α F ℝ) : Matrix F F ℝ := 1 - proj A

omit [DecidableEq F] in
theorem proj_transpose (A : Matrix α F ℝ) : (proj A)ᵀ = proj A := by
  simp [proj, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc]

omit [DecidableEq F] in
theorem proj_mul_proj {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) : proj A * proj A = proj A := by
  have h1 := nonsing_inv_mul (A * Aᵀ) (isUnit_iff_ne_zero.mpr h)
  calc proj A * proj A = Aᵀ * ((A * Aᵀ)⁻¹ * (A * Aᵀ)) * (A * Aᵀ)⁻¹ * A := by
        simp only [proj, Matrix.mul_assoc]
    _ = proj A := by rw [h1, Matrix.mul_one, proj]

theorem res_transpose (A : Matrix α F ℝ) : (res A)ᵀ = res A := by
  rw [res, transpose_sub, transpose_one, proj_transpose]

theorem res_mul_res {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) : res A * res A = res A := by
  rw [res, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, proj_mul_proj h,
    sub_self, sub_zero]

theorem res_eq {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) : res A = res A * (res A)ᵀ := by
  rw [res_transpose, res_mul_res h]

omit [DecidableEq F] in
theorem proj_eq {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) : proj A = proj A * (proj A)ᵀ := by
  rw [proj_transpose, proj_mul_proj h]

omit [DecidableEq F] in
theorem trace_proj {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) :
    (proj A).trace = Fintype.card α := by
  rw [proj, trace_mul_cycle, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), trace_one]

omit [Fintype β] [DecidableEq β] in
/-- The Gram matrix of vectors projected off the span of the rows of `A`. -/
theorem residual_gram {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) (B : Matrix β F ℝ) :
    B * res A * Bᵀ = (B * res A) * (B * res A)ᵀ := by
  calc B * res A * Bᵀ = B * (res A * (res A)ᵀ) * Bᵀ := by rw [← res_eq h]
    _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]

/-- The Gram determinant of two families is that of the first times that of the second after
projection off the first. -/
theorem det_stack {A : Matrix α F ℝ} (h : (A * Aᵀ).det ≠ 0) (B : Matrix β F ℝ) :
    (fromRows A B * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B * res A * Bᵀ).det := by
  have : Invertible (A * Aᵀ) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  rw [transpose_fromRows, fromRows_mul_fromCols, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  simp only [res, proj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- **Fischer's inequality** for the Gram determinant of two families. -/
theorem det_stack_le {A : Matrix α F ℝ} {B : Matrix β F ℝ} (hA : (A * Aᵀ).det ≠ 0)
    (h : (fromRows A B * (fromRows A B)ᵀ).det ≠ 0) :
    (fromRows A B * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rw [det_stack hA] at h ⊢
  refine mul_le_mul_of_nonneg_left ?_ (gram_posDef hA).det_pos.le
  have h1 : (B * res A * Bᵀ).PosDef := by
    rw [residual_gram hA] at h ⊢
    exact gram_posDef (right_ne_zero_of_mul h)
  have h2 : (B * Bᵀ - B * res A * Bᵀ).PosSemidef := by
    have e : B * Bᵀ - B * res A * Bᵀ = (B * proj A) * (B * proj A)ᵀ := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B (proj A), ← proj_eq hA, res,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_sub_cancel]
    rw [e]
    exact gram_posSemidef _
  have h3 : (B * Bᵀ).PosDef := by
    have := h1.add_posSemidef h2
    rwa [add_sub_cancel] at this
  exact det_mono h1 h3 h2

/-- Gram determinants are submodular. -/
theorem det_submodular {A : Matrix α F ℝ} {B : Matrix β F ℝ} {C : Matrix γ F ℝ}
    (hA : (A * Aᵀ).det ≠ 0) (hB : (fromRows A B * (fromRows A B)ᵀ).det ≠ 0)
    (h : (fromRows A (fromRows B C) * (fromRows A (fromRows B C))ᵀ).det ≠ 0) :
    (fromRows A (fromRows B C) * (fromRows A (fromRows B C))ᵀ).det * (A * Aᵀ).det ≤
      (fromRows A B * (fromRows A B)ᵀ).det * (fromRows A C * (fromRows A C)ᵀ).det := by
  rw [det_stack hA, residual_gram hA, fromRows_mul] at h ⊢
  rw [det_stack hA, residual_gram hA] at hB ⊢
  rw [det_stack hA C, residual_gram hA C]
  have h1 := det_stack_le (right_ne_zero_of_mul hB) (right_ne_zero_of_mul h)
  have h2 := (gram_posDef hA).det_pos.le
  calc _ = (A * Aᵀ).det * (A * Aᵀ).det * _ := by ring
    _ ≤ (A * Aᵀ).det * (A * Aᵀ).det * _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h2)
    _ = _ := by ring

/-! ### Restriction to some coordinates -/

/-- The columns of `B` that satisfy `p`. -/
def sel (B : Matrix α F ℝ) (p : F → Prop) : Matrix α {e // p e} ℝ := B.submatrix id Subtype.val

omit [Fintype α] [DecidableEq α] [DecidableEq F] in
theorem sel_mul (B : Matrix α F ℝ) (p : F → Prop) [DecidablePred p] :
    sel B p * (sel B p)ᵀ + sel B (fun e ↦ ¬p e) * (sel B fun e ↦ ¬p e)ᵀ = B * Bᵀ := by
  ext i k
  simp only [Matrix.add_apply, Matrix.mul_apply, sel, submatrix_apply, transpose_apply, id]
  exact Fintype.sum_subtype_add_sum_subtype p fun e ↦ B i e * B k e

omit [DecidableEq F] in
theorem sel_posDef {B : Matrix α F ℝ} {p : F → Prop} [DecidablePred p]
    (h : 0 < (sel B p * (sel B p)ᵀ).det) : (B * Bᵀ).PosDef := by
  rw [← sel_mul B p]
  exact (gram_posDef h.ne').add_posSemidef (gram_posSemidef _)

omit [DecidableEq F] in
theorem trace_sel (B : Matrix α F ℝ) (p : F → Prop) [DecidablePred p] :
    ((B * Bᵀ)⁻¹ * (sel B p * (sel B p)ᵀ)).trace = ∑ e : {e // p e}, proj B e e := by
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [diag_apply, proj, Matrix.mul_apply, sel, submatrix_apply, transpose_apply, id]

omit [DecidableEq F] in
/-- If the restriction to the coordinates in `p` has Gram determinant at least one, then the whole
Gram determinant is bounded below by the weight of these coordinates in the projection. -/
theorem primal_bound {B : Matrix α F ℝ} {p : F → Prop} [DecidablePred p]
    (h : 1 ≤ (sel B p * (sel B p)ᵀ).det) {l : ℝ} (hl : 0 < l) :
    Fintype.card α * (1 - log l) ≤
      log (B * Bᵀ).det + (∑ e : {e // p e}, proj B e e) / l := by
  have h1 := log_det_le_relative (sel_posDef (one_pos.trans_le h))
    (gram_posDef (one_pos.trans_le h).ne') hl
  rw [trace_sel] at h1
  linarith [log_nonneg h]

/-- The same bound in terms of the coordinates outside `p`. -/
theorem dual_bound {B : Matrix α F ℝ} {p : F → Prop} [DecidablePred p]
    (h : 1 ≤ (sel B p * (sel B p)ᵀ).det) {l : ℝ} (hl : 0 < l) :
    Fintype.card {e // ¬p e} * (1 - log l) ≤ log (B * Bᵀ).det +
      (Fintype.card {e // ¬p e} - ∑ e : {e // ¬p e}, proj B e e) / l := by
  have hG := sel_posDef (one_pos.trans_le h)
  have hu := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  set C := sel B fun e ↦ ¬p e with hC
  set X := (res B).submatrix (Subtype.val : {e // ¬p e} → F) Subtype.val with hX
  have e1 : X = 1 - Cᵀ * ((B * Bᵀ)⁻¹ * C) := by
    ext i k
    simp only [hX, hC, res, proj, submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Subtype.ext_iff, Matrix.mul_assoc]
    rfl
  have e2 : (B * Bᵀ).det * X.det = (sel B p * (sel B p)ᵀ).det := by
    rw [e1, det_one_sub_mul_comm, ← det_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
      ← sel_mul B p, add_sub_cancel_right]
  have hpos : 0 < X.det :=
    pos_of_mul_pos_right (e2 ▸ one_pos.trans_le h) hG.det_pos.le
  have hXd : X.PosDef := by
    refine PosSemidef.posDef_iff_det_ne_zero ?_ |>.mpr hpos.ne'
    have h1 : (res B).PosSemidef := by
      rw [res_eq hG.det_pos.ne']
      exact gram_posSemidef _
    exact h1.submatrix _
  have h1 := log_det_le hXd hl
  have h2 : X.trace = Fintype.card {e // ¬p e} - ∑ e : {e // ¬p e}, proj B e e := by
    simp [hX, res, trace, Finset.sum_sub_distrib]
  have h3 := log_nonneg h
  rw [← e2, log_mul hG.det_pos.ne' hpos.ne'] at h3
  rw [h2] at h1
  linarith

end StatMech.CutCount.LatticeDet
