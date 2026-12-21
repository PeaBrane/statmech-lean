module

public import StatMech.FK.SquareDual

/-! Euler's formula and connectivity of the finite square dual, including the outer face. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox

private def eastStarts (m : ℕ) := Ico (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m
private def northStarts (m : ℕ) := Icc (-(m : ℤ)) m ×ˢ Ico (-(m : ℤ)) m

private def edgeOfStart (m : ℕ) : ↥(eastStarts m) ⊕ ↥(northStarts m) → Edge m
  | .inl p => by
    have hp := p.property
    simp only [eastStarts, mem_product, mem_Ico, mem_Icc] at hp
    refine ⟨(⟨p.val, ?_⟩, ⟨(p.val.1 + 1, p.val.2), ?_⟩), Or.inl ⟨rfl, rfl⟩⟩ <;>
      simp only [box, mem_product, mem_Icc] <;> omega
  | .inr p => by
    have hp := p.property
    simp only [northStarts, mem_product, mem_Icc, mem_Ico] at hp
    refine ⟨(⟨p.val, ?_⟩, ⟨(p.val.1, p.val.2 + 1), ?_⟩), Or.inr ⟨rfl, rfl⟩⟩ <;>
      simp only [box, mem_product, mem_Icc] <;> omega

private theorem edgeOfStart_bijective (m : ℕ) : Function.Bijective (edgeOfStart m) := by
  constructor
  · rintro (p | p) (q | q) h <;>
      simp only [edgeOfStart, Subtype.ext_iff, Prod.ext_iff, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h ⊢ <;> omega
  rintro ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, h⟩
  simp only [box, mem_product, mem_Icc, Forward] at hp hq h
  rcases h with h | h
  · refine ⟨.inl ⟨p, ?_⟩, ?_⟩
    · simp only [eastStarts, mem_product, mem_Ico, mem_Icc]
      omega
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext h.1.symm h.2.symm)))
  refine ⟨.inr ⟨p, ?_⟩, ?_⟩
  · simp only [northStarts, mem_product, mem_Icc, mem_Ico]
    omega
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext h.1.symm h.2.symm)))

/-- Each bond orientation has one short and one long side in its rectangle of starts. -/
theorem square_euler (m : ℕ) :
    Fintype.card (Vertex m) + Fintype.card (Face m) = Fintype.card (Edge m) + 2 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (edgeOfStart_bijective m))]
  simp only [Vertex, Face, Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
  simp only [box, cells, eastStarts, northStarts, card_product, Int.card_Icc, Int.card_Ico]
  rw [show ((m : ℤ) + 1 - -(m : ℤ)).toNat = ((m : ℤ) - -(m : ℤ)).toNat + 1 by omega]
  ring

private theorem faceAt_linked_outside (m : ℕ) (p : ℤ × ℤ) :
    (dualNet m).Linked univ (faceAt m p) none := by
  induction p using (measure fun p : ℤ × ℤ ↦ (p.1 + m + 1).toNat).wf.induction with
  | h p ih =>
    by_cases hp : p ∈ cells m
    · simp only [cells, mem_product, mem_Ico] at hp
      have hn : p ∈ northStarts m := by
        simp only [northStarts, mem_product, mem_Icc, mem_Ico]
        omega
      let e := edgeOfStart m (.inr ⟨p, hn⟩)
      have step : (dualNet m).Linked univ (faceAt m p) (faceAt m (p.1 - 1, p.2)) := by
        simpa [e, edgeOfStart, dualNet, across] using (dualNet m).edge_linked univ (mem_univ e)
      refine Eq.trans step (ih (p.1 - 1, p.2) ?_)
      change (p.1 - 1 + m + 1).toNat < (p.1 + m + 1).toNat
      omega
    rw [faceAt, dite_eq_right hp]
    rfl

/-- Moving west across north bonds links every interior face to the exterior. -/
theorem dual_connected {m : ℕ} (x y : Face m) : (dualNet m).Linked Finset.univ x y := by
  have out : ∀ f : Face m, (dualNet m).Linked univ f none := by
    rintro (_ | f)
    · rfl
    rw [← faceAt_some.mpr (rfl : f.val = f.val)]
    exact faceAt_linked_outside m f.val
  exact Eq.trans (out x) (Eq.symm (out y))

end StatMech.ThreeState.SquareBox
