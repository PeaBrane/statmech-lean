module

public import StatMech.CFT.Reflection.Hilbert
public import StatMech.CFT.Reflection.Cayley

/-!
# Disk words, including insertions at the origin

Cayley coordinates define all vectors in a single finite chart. Each point
contributes one power of the local length scale, with spin dimension 2/15.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS

abbrev DiskSites (n : ℕ) := {x : Fin n → ℂ // Function.Injective x ∧ ∀ i, ‖x i‖ < 1}

variable {n : ℕ}

def chart (x : DiskSites n) : UpperSites n :=
  ⟨cayley.apply ∘ x.val, cayley.injective x.property.1 (fun i ↦ cayley_denom (x.property.2 i)),
    fun i ↦ cayley_upper (x.property.2 i)⟩

def multiplier (x : DiskSites n) : ℝ :=
  ∏ i, cayley.jac (x.val i) ^ ((2 : ℝ) / 15)

theorem multiplier_pos (x : DiskSites n) : 0 < multiplier x :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
    (cayley.jac_pos (cayley_denom (x.property.2 i))) _

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))

def diskVec (s : Fin n → Bool) (x : DiskSites n) : G.H :=
  (↑(multiplier x) : ℂ) • G.vec (upperWord s (chart x))

private theorem coord (i : Fin n) : Continuous (fun x : DiskSites n ↦ x.val i) :=
  (continuous_apply i (A := fun _ : Fin n ↦ ℂ)).comp continuous_subtype_val

private theorem denom (i : Fin n) : Continuous (fun x : DiskSites n ↦ cayley.denom (x.val i)) :=
  ((coord i).const_mul _).add_const _

theorem continuous_chart : Continuous (chart (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (((coord i).const_mul cayley.a).add_const cayley.b).div (denom i)
    (fun x ↦ cayley_denom (x.property.2 i))

theorem continuous_multiplier : Continuous (multiplier (n := n)) := by
  apply continuous_finsetProd
  intro i _
  have hj : Continuous (fun x : DiskSites n ↦ cayley.jac (x.val i)) :=
    continuous_const.div ((denom i).norm.pow 2)
      (fun x ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (cayley_denom (x.property.2 i))))
  exact hj.rpow_const fun x ↦ Or.inl (cayley.jac_pos (cayley_denom (x.property.2 i))).ne'

theorem continuous_diskVec (s : Fin n → Bool) :
    Continuous (diskVec A G s) :=
  (Complex.continuous_ofReal.comp continuous_multiplier).smul
    ((continuous_upper A G s).comp continuous_chart)

end StatMech.ThreeState.OS
