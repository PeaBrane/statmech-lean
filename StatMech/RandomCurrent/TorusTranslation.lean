module

public import StatMech.RandomCurrent.Torus

/-! Translation of a periodic spin configuration leaves all nearest-neighbor couplings
unchanged. Thus the zero mode of ADCS §3.3 can be computed at any single site. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N]

theorem nextV_translate (i : Fin 3) (x v : Vertex N) :
    nextV i (x + v) = nextV i x + v := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [nextV, add_right_comm]
  · simp [nextV, hj]

theorem spinWeight_translate (β : ℝ) (σ : Vertex N → Bit) (v : Vertex N) :
    spinWeight (net N) (coupling N β) (fun x ↦ σ (x + v)) =
      spinWeight (net N) (coupling N β) σ := by
  unfold spinWeight
  congr 1
  refine Fintype.sum_equiv ((Equiv.refl (Fin 3)).prodCongr (Equiv.addRight v)) _ _ ?_
  rintro ⟨i, x⟩
  change β * (spin (σ (x + v)) * spin (σ (nextV i x + v))) =
    β * (spin (σ (x + v)) * spin (σ (nextV i (x + v))))
  rw [nextV_translate]

theorem two_translate (β : ℝ) (x y v : Vertex N) : two β (x + v) (y + v) = two β x y := by
  unfold two
  rw [corr_pair_eq_spin, corr_pair_eq_spin]
  congr 1
  let e := (Equiv.addRight v).symm.arrowCongr (Equiv.refl Bit)
  refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
  exact congrArg (spin (σ (x + v)) * spin (σ (y + v)) * ·) (spinWeight_translate β σ v).symm

theorem two_comm (β : ℝ) (x y : Vertex N) : two β x y = two β y x := by
  unfold two
  rw [pair_comm]

theorem two_of_sub_eq (β : ℝ) {x y z w : Vertex N} (h : x - y = z - w) :
    two β x y = two β z w := by
  rw [← two_translate β x y (-y), ← two_translate β z w (-w)]
  simp only [← sub_eq_add_neg, sub_self, h]

/-- Displacements may be recorded before reduction modulo the side length. -/
theorem two_of_coord_sub_eq (β : ℝ) {x y z w : Vertex N}
    (h : coord x - coord y = coord z - coord w) : two β x y = two β z w := by
  apply two_of_sub_eq
  rw [sub_eq_sub_iff_add_eq_add]
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply, coord] at hi
  apply Fin.ext
  simp only [Pi.add_apply, Fin.val_add]
  congr 1
  omega

theorem row_sum_eq (β : ℝ) (x z : Vertex N) :
    ∑ y, two β x y = ∑ y, two β z y := by
  refine Fintype.sum_equiv (Equiv.addRight (z - x)) _ _ fun y ↦ ?_
  change two β x y = two β z (y + (z - x))
  simpa only [add_comm x (z - x), sub_add_cancel] using (two_translate β x y (z - x)).symm

theorem zeroMode_eq_row (β : ℝ) (x : Vertex N) :
    zeroMode N β = (∑ y, two β x y) / (N : ℝ) ^ 3 := by
  have h : ∑ z, ∑ y, two β z y = ∑ _z : Vertex N, ∑ y, two β x y :=
    Fintype.sum_congr _ _ fun z ↦ row_sum_eq β z x
  have hN : (N : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [zeroMode, h, sum_const, card_univ, card_vertex, nsmul_eq_mul, Nat.cast_pow,
    sq, mul_div_mul_left _ _ hN]

end StatMech.RandomCurrent.Torus
