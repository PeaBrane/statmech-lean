module

public import StatMech.CFT.SpinNull
public import StatMech.CFT.SpinPolynomial

/-!
# From the spin null vector to the chiral selection rule

A linear functional on spin descendants represents a reduced three-point
matrix element with two fixed endpoints. Its Ward recursion through level six
is an input. The null vector, polynomial and shift restriction then follow.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState

/-- The scalar expression is exactly the image of the Virasoro descendant. -/
theorem spinCombination_word {H : Type*} [AddCommGroup H] [Module ℂ H]
    (R : Virasoro H (4 / 5)) (v : H) (φ : H →ₗ[ℂ] ℂ) :
    spinCombination (fun w ↦ φ (R.word w v)) = φ (R.spinNull v) := by
  simp only [spinCombination, Virasoro.spinNull, map_add, map_smul, smul_eq_mul]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {R : Virasoro K (4 / 5)} {v : K} {a b x : ℂ}

/-- Without dividing by the primary coefficient, the null relation gives a
polynomial annihilator for the reduced matrix element. -/
theorem spin_annihilator (hu : R.IsUnitary) (hv : R.HighestWeight (1 / 15) v)
    (φ : K →ₗ[ℂ] ℂ) (hw : ReducedWard a b (fun w ↦ φ (R.word w v))) :
    spinPolynomial a b * φ v = 0 := by
  have h := hw.combination
  rw [spinCombination_word, Virasoro.spin_null hu hv, map_zero, Virasoro.word_nil] at h
  exact h.symm

/-- Equation (7.4) in one chirality, for a nonzero primary matrix element. -/
theorem spin_rule (hu : R.IsUnitary) (hv : R.HighestWeight (1 / 15) v)
    (φ : K →ₗ[ℂ] ℂ) (hw : ReducedWard (kacWeight x) b (fun w ↦ φ (R.word w v)))
    (hn : φ v ≠ 0) : SpinShift x b :=
  (spinPolynomial_zero_iff x b).mp ((mul_eq_zero.mp (spin_annihilator hu hv φ hw)).resolve_right hn)

/-- Integer labels of opposite parity cannot couple through this spin. -/
theorem spin_parity_vanish {m n : ℤ} (hu : R.IsUnitary) (hv : R.HighestWeight (1 / 15) v)
    (φ : K →ₗ[ℂ] ℂ)
    (hw : ReducedWard (kacWeight m) (kacWeight n) (fun w ↦ φ (R.word w v)))
    (hne : n % 2 ≠ m % 2) : φ v = 0 :=
  by_contra fun hn ↦ hne (spin_rule hu hv φ hw hn).parity

end StatMech.ThreeState
