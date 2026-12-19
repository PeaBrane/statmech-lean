module

public import StatMech.CFT.Reflection.Disk

/-!
# Radial Gram formula for arbitrary disk words

The Cayley factors cancel on the right. On the reflected left each site contributes
the power of its radius from circle inversion. Only the left sites need to avoid zero
in this finite chart.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StatMech.ThreeState.OS
open ThermalPair

private theorem disk_scale {n m : ℕ} (x : DiskSites n) (y : DiskSites m)
    (hx : ∀ i, x.val i ≠ 0) :
    multiplier x * multiplier y * (∏ i, cayley.jac
      (Fin.append (fun i ↦ reflect (x.val (Fin.rev i))) y.val i) ^ ((-2 : ℝ) / 15)) =
      ∏ i, ‖x.val i‖ ^ ((-4 : ℝ) / 15) := by
  have hr := Equiv.prod_comp Fin.revPerm fun i ↦ cayley.jac (reflect (x.val i)) ^ ((-2 : ℝ) / 15)
  simp only [Fin.revPerm_apply] at hr
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, hr, multiplier]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hy : (∏ i, cayley.jac (y.val i) ^ ((2 : ℝ) / 15) *
      cayley.jac (y.val i) ^ ((-2 : ℝ) / 15)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ scale_cancel (y.property.2 i)
  rw [hy, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ reflected_scale (x.property.2 i) (hx i)

/-- The radial inner product is the ordered correlation of the circle-reflected
first word and the second, with the primary factors for reflection. -/
theorem diskVec_inner (A : SquareBox.ArmInput) (G : GramSpace (gram A.F)) {n m : ℕ}
    (s : Fin n → Bool) (t : Fin m → Bool) (x : DiskSites n) (y : DiskSites m)
    (hx : ∀ i, x.val i ≠ 0) :
    ⟪diskVec A G s x, diskVec A G t y⟫_ℂ =
      ↑(∏ i, ‖x.val i‖ ^ ((-4 : ℝ) / 15)) * A.F (n+m) (Fin.append (fun i ↦ !(s (Fin.rev i))) t)
        (Fin.append (fun i ↦ reflect (x.val (Fin.rev i))) y.val) := by
  let z := Fin.append (fun i ↦ reflect (x.val (Fin.rev i))) y.val
  let X := upperWord s (chart x)
  let Y := upperWord t (chart y)
  have hp : Eq (α := Fin (n+m) → ℂ) (points X Y) (cayley.apply ∘ z) := by
    change Fin.append (fun i ↦ conj (cayley.apply (x.val (Fin.rev i)))) (cayley.apply ∘ y.val) =
      cayley.apply ∘ z
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, z, Fin.append_left]
      exact (cayley_reflect (hx _)).symm
    | right j =>
      simp only [Function.comp_apply, z, Fin.append_right]
  have hi : Function.Injective z := by
    have h := points_injective X Y
    rw [hp] at h
    exact h.of_comp
  have hd (i) : cayley.denom (z i) ≠ 0 := by
    cases i using Fin.addCases with
    | left j =>
      simp only [z, Fin.append_left]
      exact reflected_denom_ne (x.property.2 _) (hx _)
    | right j =>
      simp only [z, Fin.append_right]
      exact cayley_denom (y.property.2 j)
  rw [diskVec, diskVec, inner_smul_left, inner_smul_right, Complex.conj_ofReal, G.inner, gram, hp]
  change ↑(multiplier x) * (↑(multiplier y) * A.F (n+m)
    (Fin.append (fun i ↦ !(s (Fin.rev i))) t) (cayley.apply ∘ z)) = _
  rw [A.covariant _ _ hi cayley hd, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, disk_scale x y hx]

end StatMech.ThreeState.OS
