module

public import StatMech.CFT.Reflection.FiniteCross

/-! # Inner and reflected outer charges on each open cluster -/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

def innerMarks (k R : ℕ) (Y : UpperWord) : Fin Y.n → (normalized k R).V :=
  (normalized k R).site ∘ squarePoint k ∘ cell k ∘ Y.x

def outerMarks (k R : ℕ) (X : UpperWord) : Fin X.n → (normalized k R).V :=
  (normalized k R).site ∘ squarePoint k ∘ mirror ∘ cell k ∘ X.x

/-- Reflection flips the outer charges. Reversing their order preserves each cluster sum. -/
theorem chargeEvent_iff (k R : ℕ) (X Y : UpperWord) (A : Finset (normalized k R).E) :
    chargeEvent k R X Y A ↔ ∀ c,
      fiberCharge ((normalized k R).net.block A ∘ innerMarks k R Y) (clock ∘ Y.s) c +
      fiberCharge ((normalized k R).net.block A ∘ outerMarks k R X) (fun i ↦ clock (!(X.s i))) c =
        0 := by
  unfold chargeEvent SpinMesh.balanced Network.Neutral
  refine forall_congr' fun c ↦ ?_
  simp only [fiberCharge, Finset.sum_filter]
  rw [Fin.sum_univ_add (a := X.n) (b := Y.n), add_comm]
  simp only [Function.comp_apply, latticeSites, signs, Fin.append_left, Fin.append_right,
    innerMarks, outerMarks]
  apply iff_of_eq
  congr 2
  exact Equiv.sum_comp Fin.revPerm fun i : Fin X.n ↦
    if (normalized k R).net.block A (outerMarks k R X i) = c then clock (!(X.s i)) else 0

end StatMech.ThreeState.OS
