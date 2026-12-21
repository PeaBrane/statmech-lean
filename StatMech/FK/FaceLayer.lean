module

public import StatMech.FK.ProtectedFaces

/-!
# Square layers of the finite dual

The layer of an inner face is the least integer radius of a square containing it.
The outer face sits one layer beyond the box, so even a boundary bond changes the
layer by at most one.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open SpinExhaustion

/-- The southwest corner of a face in `cells k` has coordinates in `[-k, k)`. -/
def faceLayer (m : ℕ) : Face m → ℕ
  | none => m + 1
  | some p => max (max (-p.val.1).toNat (p.val.1 + 1).toNat)
      (max (-p.val.2).toNat (p.val.2 + 1).toNat)

variable {k m : ℕ}

@[simp] theorem faceLayer_none (m : ℕ) : faceLayer m none = m + 1 := rfl

theorem faceLayer_some_le_iff {p : ↥(cells m)} :
    faceLayer m (some p) ≤ k ↔ p.val ∈ cells k := by
  simp only [faceLayer, max_le_iff, cells, mem_product, mem_Ico]
  omega

theorem faceLayer_faceAt_le_iff (hm : k ≤ m) (p : ℤ × ℤ) :
    faceLayer m (faceAt m p) ≤ k ↔ p ∈ cells k := by
  unfold faceAt
  split
  · exact faceLayer_some_le_iff
  next hp =>
    change m + 1 ≤ k ↔ p ∈ cells k
    simp only [cells, mem_product, mem_Ico] at hp ⊢
    omega

private theorem faceLayer_le_succ (x : Face m) : faceLayer m x ≤ m + 1 := by
  cases x with
  | none => exact le_rfl
  | some p => exact Nat.le_succ_of_le (faceLayer_some_le_iff.mpr p.property)

private theorem faceLayer_near (m : ℕ) (p q : ℤ × ℤ)
    (h₁ : q.1 - 1 ≤ p.1 ∧ p.1 ≤ q.1 + 1) (h₂ : q.2 - 1 ≤ p.2 ∧ p.2 ≤ q.2 + 1) :
    faceLayer m (faceAt m p) ≤ faceLayer m (faceAt m q) + 1 := by
  by_cases h : faceLayer m (faceAt m q) < m
  · have hq := (faceLayer_faceAt_le_iff h.le q).mp le_rfl
    apply (faceLayer_faceAt_le_iff h p).mpr
    simp only [cells, mem_product, mem_Ico] at hq ⊢
    omega
  exact (faceLayer_le_succ _).trans (Nat.succ_le_succ (le_of_not_gt h))

/-- Every dual edge stays in a layer or crosses just one layer boundary. -/
theorem faceLayer_step (m : ℕ) (e : Edge m) :
    faceLayer m ((dualNet m).src e) ≤ faceLayer m ((dualNet m).dst e) + 1 ∧
    faceLayer m ((dualNet m).dst e) ≤ faceLayer m ((dualNet m).src e) + 1 := by
  simp only [dualNet, across]
  split <;> constructor <;> apply faceLayer_near <;> omega

/-- Every face touching the open Euclidean disc is in the square of radius `k`. -/
theorem faceLayer_protected {v : ℝ} {k m : ℕ} (hv : v ≤ (k : ℝ)) (hm : k ≤ m)
    (x : Face m) (hx : x ∈ protectedFaces v m) : faceLayer m x ≤ k := by
  obtain ⟨y, hy, h⟩ := hx
  have h₁ : |(y.val.1 : ℝ)| < (k : ℝ) := by
    simpa [squarePoint] using (Complex.abs_re_le_norm _).trans_lt (lt_of_lt_of_le hy hv)
  have h₂ : |(y.val.2 : ℝ)| < (k : ℝ) := by
    simpa [squarePoint] using (Complex.abs_im_le_norm _).trans_lt (lt_of_lt_of_le hy hv)
  have hb : |y.val.1| < (k : ℤ) ∧ |y.val.2| < (k : ℤ) := by exact_mod_cast And.intro h₁ h₂
  simp only [abs_lt] at hb
  rcases h with rfl | rfl | rfl | rfl <;> rw [faceLayer_faceAt_le_iff hm] <;>
    simp only [cells, mem_product, mem_Ico] <;> omega

/-- The exterior face and all cells outside the square lie strictly beyond layer `k`. -/
theorem faceLayer_out {k m : ℕ} (hm : k ≤ m) (x : Face m)
    (hx : match x with
      | none => True
      | some p => p.val ∉ cells k) :
    k < faceLayer m x := by
  cases x with
  | none => exact Nat.lt_succ_of_le hm
  | some p => exact lt_of_not_ge (fun h ↦ hx (faceLayer_some_le_iff.mp h))

end StatMech.ThreeState.SquareBox.Increasing
