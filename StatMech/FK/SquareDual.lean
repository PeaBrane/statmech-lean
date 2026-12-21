module

public import StatMech.Potts.SquareBox
public import StatMech.RandomCurrent.Paths

/-! The finite plane dual of the induced square. Each inner face is named by
its southwest corner. All other squares belong to the single outer face. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox

def cells (m : ℕ) := Ico (-(m : ℤ)) m ×ˢ Ico (-(m : ℤ)) m

abbrev Face (m : ℕ) := Option ↥(cells m)

def faceAt (m : ℕ) (p : ℤ × ℤ) : Face m :=
  if h : p ∈ cells m then some ⟨p, h⟩ else none

/-- The other face is south of an east edge and west of a north edge. -/
def across {m : ℕ} (e : Edge m) : ℤ × ℤ :=
  let p := e.val.1.val
  if e.val.2.val.1 = p.1 + 1 then (p.1, p.2 - 1) else (p.1 - 1, p.2)

def dualNet (m : ℕ) : Network (Face m) (Edge m) where
  src e := faceAt m e.val.1.val
  dst e := faceAt m (across e)

@[simp] theorem faceAt_some {m : ℕ} {p : ℤ × ℤ} {f : ↥(cells m)} :
    faceAt m p = some f ↔ p = f.val := by
  by_cases hp : p ∈ cells m
  · simp [faceAt, hp, Subtype.ext_iff]
  simp only [faceAt, dite_eq_right hp, reduceCtorEq, false_iff]
  rintro rfl
  exact hp f.property

end StatMech.ThreeState.SquareBox
