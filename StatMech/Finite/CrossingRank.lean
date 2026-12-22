module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Contracting a two-pairing approximation of two independent copies of a finite table.
The error is measured after adding the summands, so cancellation is unrestricted. -/
@[expose] public section
noncomputable section
open Finset
open scoped Kronecker

namespace StatMech.CrossingRank

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (P : Matrix X Y ℂ) (U : Matrix (X × X) (Y × Y) ℂ) (V : Matrix (X × Y) (X × Y) ℂ)

/-- Entrywise ℓ¹ error for the cuts `ij|kl` and `il|jk` together. -/
def crossingError : ℝ :=
  ∑ i, ∑ k, ∑ j, ∑ l, ‖P i k * P j l - (U (i, j) (k, l) + V (i, l) (j, k))‖

/-- Sum out the second copy of the table. -/
def contract : Matrix X Y ℂ :=
  Matrix.of fun i k ↦ ∑ j, ∑ l, (U (i, j) (k, l) + V (i, l) (j, k))

omit [Fintype X] in
private theorem rank_add_le (A B : Matrix X Y ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Each cut separates the two summed indices, so each contraction is a matrix product. -/
theorem rank_contract_le : (contract U V).rank ≤ U.rank + V.rank := by
  classical
  let L₁ : Matrix X (X × X) ℂ := Matrix.of fun i p ↦ if p.1 = i then 1 else 0
  let L₂ : Matrix X (X × Y) ℂ := Matrix.of fun i p ↦ if p.1 = i then 1 else 0
  let R₁ : Matrix (Y × Y) Y ℂ := Matrix.of fun p k ↦ if p.1 = k then 1 else 0
  let R₂ : Matrix (X × Y) Y ℂ := Matrix.of fun p k ↦ if p.2 = k then 1 else 0
  have h : contract U V = L₁ * (U * R₁) + L₂ * (V * R₂) := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [contract, Matrix.of_apply, Matrix.add_apply, sum_add_distrib]
    congr 1
    · simp [Matrix.mul_apply, Fintype.sum_prod_type_right, L₁, R₁, ite_mul, mul_ite]
    · rw [sum_comm, Matrix.mul_apply]
      simp [Fintype.sum_prod_type_right, L₂, ite_mul]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, R₂, mul_ite]
  rw [h]
  exact (rank_add_le _ _).trans (Nat.add_le_add
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)))

/-- For a normalized table the entrywise ℓ¹ error cannot increase under contraction. -/
theorem contract_error_le (hP : ∑ j, ∑ l, P j l = 1) :
    ∑ i, ∑ k, ‖P i k - contract U V i k‖ ≤ crossingError P U V := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ ?_
  have h : P i k - contract U V i k =
      ∑ j, ∑ l, (P i k * P j l - (U (i, j) (k, l) + V (i, l) (j, k))) := by
    simp [contract, sum_sub_distrib, ← mul_sum, hP]
  rw [h]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)

private theorem rank_factorization :
    ∃ (A : Matrix X (Fin P.rank) ℂ) (B : Matrix (Fin P.rank) Y ℂ), P = A * B := by
  classical
  let b : Module.Basis (Fin P.rank) ℂ (LinearMap.range P.mulVecLin) :=
    Module.finBasis ℂ (LinearMap.range P.mulVecLin)
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℂ X) (LinearMap.range P.mulVecLin).subtype,
    LinearMap.toMatrix (Pi.basisFun ℂ Y) b P.mulVecLin.rangeRestrict, ?_⟩
  rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_eq_toMatrix']
  exact (LinearMap.toMatrix'_toLin' P).symm

/-- The exact two-copy tensor on the first cut factors through a pair of rank indices. -/
theorem rank_kronecker_self_le : (P ⊗ₖ P).rank ≤ P.rank ^ 2 := by
  obtain ⟨A, B, h⟩ := rank_factorization P
  calc
    (P ⊗ₖ P).rank = ((A ⊗ₖ A) * (B ⊗ₖ B)).rank := by
      rw [← Matrix.mul_kronecker_mul, ← h]
    _ ≤ (A ⊗ₖ A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ P.rank ^ 2 := by simpa [sq] using (A ⊗ₖ A).rank_le_card_width

/-- Least complex matrix rank at entrywise ℓ¹ error at most `ε`, for `0 ≤ ε`. -/
def approxRank (ε : ℝ) : ℕ :=
  sInf {r | ∃ M : Matrix X Y ℂ, (∑ i, ∑ k, ‖P i k - M i k‖) ≤ ε ∧ M.rank = r}

/-- There is a matrix attaining the minimum rank at any nonnegative tolerance. -/
theorem exists_approxRank {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : Matrix X Y ℂ, (∑ i, ∑ k, ‖P i k - M i k‖) ≤ ε ∧ M.rank = approxRank P ε := by
  have h : P.rank ∈ {r | ∃ M : Matrix X Y ℂ, (∑ i, ∑ k, ‖P i k - M i k‖) ≤ ε ∧ M.rank = r} :=
    ⟨P, by simpa using hε, rfl⟩
  exact Nat.sInf_mem (Set.nonempty_of_mem h)

/-- Common rank bounds achievable on the two cuts at error at most `ε`. -/
def admissibleWidths (ε : ℝ) : Set ℕ :=
  {w | ∃ (A : Matrix (X × X) (Y × Y) ℂ) (B : Matrix (X × Y) (X × Y) ℂ),
    crossingError P A B ≤ ε ∧ A.rank ≤ w ∧ B.rank ≤ w}

/-- Least possible maximum of the two ranks, for `0 ≤ ε`. -/
def width (ε : ℝ) : ℕ := sInf (admissibleWidths P ε)

/-- The minimum width lies between half the approximate rank and the squared exact rank.
Only normalization of the table is needed, even for complex entries. -/
theorem width_bounds (hP : ∑ j, ∑ l, P j l = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    approxRank P ε ≤ 2 * width P ε ∧ width P ε ≤ P.rank ^ 2 := by
  have h : P.rank ^ 2 ∈ admissibleWidths P ε := by
    refine ⟨P ⊗ₖ P, 0, ?_, rank_kronecker_self_le P, by simp⟩
    simpa [crossingError, Matrix.kronecker_apply] using hε
  refine ⟨?_, Nat.sInf_le h⟩
  obtain ⟨A, B, herr, hA, hB⟩ := Nat.sInf_mem (Set.nonempty_of_mem h)
  rw [two_mul]
  refine le_trans ?_ ((rank_contract_le A B).trans (Nat.add_le_add hA hB))
  exact Nat.sInf_le ⟨contract A B, (contract_error_le P A B hP).trans herr, rfl⟩

end StatMech.CrossingRank
