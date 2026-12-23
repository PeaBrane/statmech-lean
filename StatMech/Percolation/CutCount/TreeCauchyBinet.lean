module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Cauchy–Binet formula

The determinant of a product `A * B` of a wide and a tall matrix is the sum over all sets of
columns of `A` of the products of the maximal minors.
-/

@[expose] public section
noncomputable section
open Finset Matrix Polynomial
namespace StatMech.CutCount.TreeCauchyBinet

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant of `A * B` is the sum of the principal minors of `B * A` of the same size. -/
theorem det_mul_eq_sum_minors (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ S ∈ univ.powersetCard (Fintype.card m),
      ((B * A).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det := by
  have h : (1 + (X : R[X]) • (A * B).map C).det = (1 + (X : R[X]) • (B * A).map C).det := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]
  have h' := congrArg (fun p : R[X] ↦ p.coeff (Fintype.card m)) h
  simp only [coeff_det_one_add_X_smul_eq_sum_minors] at h'
  rw [← h', ← card_univ, powersetCard_self, sum_singleton]
  exact (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun x ↦ mem_univ x) _).symm

omit [Fintype n] in
/-- A principal minor of `B * A` of maximal size is a product of two minors. -/
theorem det_submatrix_mul (A : Matrix m n R) (B : Matrix n m R) {S : Finset n} (e : m ≃ S) :
    ((B * A).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det =
      (A.submatrix id fun i ↦ (e i : n)).det * (B.submatrix (fun i ↦ (e i : n)) id).det := by
  rw [← det_submatrix_equiv_self e, submatrix_submatrix, mul_comm, ← det_mul]
  congr 1

/-- A chosen numbering of the elements of a set of the right size. -/
def numbering {S : Finset n} (hS : S ∈ univ.powersetCard (Fintype.card m)) : m ≃ S :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, (mem_powersetCard.mp hS).2])

/-- **The Cauchy–Binet formula.** -/
theorem det_mul_eq_sum (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ S ∈ (univ.powersetCard (Fintype.card m)).attach,
      (A.submatrix id fun i ↦ (numbering S.2 i).1).det *
        (B.submatrix (fun i ↦ (numbering S.2 i).1) id).det := by
  rw [det_mul_eq_sum_minors, ← sum_attach]
  exact sum_congr rfl fun S _ ↦ det_submatrix_mul A B _

/-- **The Cauchy–Binet formula for a Gram determinant.** The determinant of `A * Aᵀ` is the sum of
the squares of the maximal minors of `A`. -/
theorem det_mul_transpose_eq_sum (A : Matrix m n R) :
    (A * Aᵀ).det = ∑ S ∈ (univ.powersetCard (Fintype.card m)).attach,
      (A.submatrix id fun i ↦ (numbering S.2 i).1).det ^ 2 := by
  rw [det_mul_eq_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← transpose_submatrix, det_transpose, sq]

end StatMech.CutCount.TreeCauchyBinet
