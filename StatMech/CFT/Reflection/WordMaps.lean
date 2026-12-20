module

public import StatMech.CFT.Reflection.DiskTotal
public import StatMech.CFT.Reflection.DiskGram

/-! # Word norms in the upper half-plane and disk -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace StatMech.ThreeState.OS

variable {n : ℕ}

/-- A one-word estimate, before extension to finite superpositions. -/
def WordBound (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) (f : ℂ → ℂ) (j : ℂ → ℝ) :
    Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x y : UpperSites n), (∀ i, y.val i = f (x.val i)) →
    (∏ i, j (x.val i) ^ ((2 : ℝ) / 15)) * ‖G.vec (upperWord s y)‖ ≤ ‖G.vec (upperWord s x)‖

def liftUp (t : ℝ) (z : ℂ) : ℂ := z + t * Complex.I

def flipUp (z : ℂ) : ℂ := -z⁻¹

def dilSites (x : DiskSites n) (r : ℝ) (hr : 0 < r) (hr' : r < 1) : DiskSites n :=
  ⟨fun i ↦ r * x.val i, fun _ _ he ↦ x.property.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he), fun i ↦ by
      rw [norm_mul, Complex.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le (x.property.2 i).le).trans_lt hr'⟩

def radVec (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) (s : Fin n → Bool)
    (x : DiskSites n) (r : ℝ) : G.H :=
  if h : 0 < r ∧ r < 1 then
    (↑((r ^ ((2 : ℝ) / 15)) ^ n) : ℂ) • diskVec A G s (dilSites x r h.1 h.2)
  else 0

theorem radVec_eq (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) (s : Fin n → Bool)
    (x : DiskSites n) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    radVec A G s x r =
      (↑((r ^ ((2 : ℝ) / 15)) ^ n) : ℂ) • diskVec A G s (dilSites x r hr hr') := by
  rw [radVec, dite_eq_left ⟨hr, hr'⟩]

end StatMech.ThreeState.OS
