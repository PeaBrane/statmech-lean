module

public import StatMech.FK.SquareDual

/-!
# Dual gradients have even primal degree

Subtracting the outer face value leaves a sum over bounded faces. For each such face,
the two pairs of edges give the same endpoint sum along the northwest–southeast diagonal.
-/
@[expose] public section
noncomputable section
open Classical Finset StatMech.RandomCurrent
namespace StatMech.ThreeState.SquareBox

private theorem cell_contribution {m : ℕ} (f : ↥(cells m)) (w : Bit) (σ : Vertex m → Bit) :
    (∑ e : Edge m, ((if (dualNet m).src e = some f then w else 0) +
      (if (dualNet m).dst e = some f then w else 0)) *
        (σ ((net m).src e) + σ ((net m).dst e))) = 0 := by
  have hf := f.property
  simp only [cells, mem_product, mem_Ico] at hf
  let a : Vertex m := ⟨f.val, by simp only [box, mem_product, mem_Icc]; omega⟩
  let b : Vertex m := ⟨(f.val.1 + 1, f.val.2), by simp only [box, mem_product, mem_Icc]; omega⟩
  let c : Vertex m := ⟨(f.val.1, f.val.2 + 1), by simp only [box, mem_product, mem_Icc]; omega⟩
  let d : Vertex m :=
    ⟨(f.val.1 + 1, f.val.2 + 1), by simp only [box, mem_product, mem_Icc]; omega⟩
  let ab : Edge m := ⟨(a, b), Or.inl ⟨rfl, rfl⟩⟩
  let ac : Edge m := ⟨(a, c), Or.inr ⟨rfl, rfl⟩⟩
  let bd : Edge m := ⟨(b, d), Or.inr ⟨rfl, rfl⟩⟩
  let cd : Edge m := ⟨(c, d), Or.inl ⟨rfl, rfl⟩⟩
  have hbc : b ≠ c := by
    simp only [b, c, Ne, Subtype.ext_iff, Prod.ext_iff]
    omega
  have hs : univ.filter (fun e ↦ (dualNet m).src e = some f) = {ab, ac} := by
    ext e
    have he := e.property
    unfold Forward at he
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, dualNet, faceAt_some,
      ab, ac, a, b, c, Subtype.ext_iff, Prod.ext_iff]
    omega
  have ht : univ.filter (fun e ↦ (dualNet m).dst e = some f) = {bd, cd} := by
    ext e
    have he := e.property
    unfold Forward at he
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, dualNet, faceAt_some,
      across, bd, cd, b, c, d, Subtype.ext_iff, Prod.ext_iff]
    split <;> omega
  have hs' : ab ≠ ac := fun h ↦ hbc (congrArg (net m).dst h)
  have ht' : bd ≠ cd := fun h ↦ hbc (congrArg (net m).src h)
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter]
  rw [hs, ht, sum_pair hs', sum_pair ht']
  change w * (σ a + σ b) + w * (σ a + σ c) + (w * (σ b + σ d) + w * (σ c + σ d)) = 0
  rw [← mul_add, ← mul_add, add_comm (σ a) (σ b), add_comm (σ c) (σ d),
    ZModModule.add_add_add_cancel, ZModModule.add_add_add_cancel, bit_add_self]

/-- The mod-two gradient of any dual coloring is a sourceless primal current. -/
theorem dual_even (m : ℕ) (ψ : Face m → Bit) :
    flux (net m) (fun e ↦ ψ ((dualNet m).src e) + ψ ((dualNet m).dst e)) = 0 := by
  let w (f : ↥(cells m)) := ψ (some f) + ψ none
  have h (p : Face m) : (∑ f, if p = some f then w f else 0) = ψ p + ψ none := by
    cases p <;> simp [w, bit_add_self]
  have hd (p q : Face m) : ψ p + ψ q =
      ∑ f, ((if p = some f then w f else 0) + (if q = some f then w f else 0)) := by
    rw [sum_add_distrib, h, h, add_add_add_comm, bit_add_self, add_zero]
  funext σ
  simp only [flux, Pi.zero_apply]
  simp_rw [hd, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun f _ ↦ cell_contribution f (w f) σ


end StatMech.ThreeState.SquareBox
